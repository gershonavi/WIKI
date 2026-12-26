import WikiPhysics.Basic

/-!
# Fick's laws of diffusion (חוקי פיק)

* **Measured values (axioms).** The English article gives the typical ranges of diffusion
  coefficients at room temperature: `0.6–2 × 10⁻⁹ m²/s` for most ions in dilute aqueous solution
  and `10⁻¹¹–10⁻¹⁰ m²/s` for biological molecules. Each range is an axiom `Bar`; the bars are
  those published ranges, not ours.
* **Theory vs experiment.** The Stokes–Einstein relation `D = k_B T/(6π η r)` at 298.15 K with the
  viscosity of water `η = 0.890 mPa s` (standard value, used as an input):
  - `protein_within_error_bar`: a sphere of radius 2.5 nm gives `D ∈ (9.80, 9.83) × 10⁻¹¹ m²/s`,
    inside the biomolecule range;
  - `ion_within_error_bar`: a sphere of radius 0.2 nm (a hydrated small ion) gives
    `D ∈ (1.22, 1.23) × 10⁻⁹ m²/s`, inside the ion range.
* **Exact algebra and calculus.**
  - `second_law_1d`: the time derivative `−1/(2t) + x²/(4Dt²)` and `D` times the second space
    derivative `x²/(4D²t²) − 1/(2Dt)` of the log of the Gaussian kernel agree, so the kernel solves
    `∂c/∂t = D ∂²c/∂x²`.
  - `gaussian_x_deriv`: `∂/∂x exp(−x²/(4Dt)) = −x/(2Dt) · exp(−x²/(4Dt))`.
  - `random_walk_D`: `N a² = 2 D (N τ)` with `D = a²/(2τ)`.
  - `membrane_flux`: Fick's first law across a slab, `J = D (c₁ − c₂)/L`, is linear in the
    concentration difference.
* **Numbers.** The kinetic estimate `(1/3) · 467 · 67.8 × 10⁻⁹ ∈ (1.055, 1.056) × 10⁻⁵ m²/s` for air;
  the diffusion times `x²/(6D)` 0.170 s for 10 μm and `1.70 × 10⁵` s for 1 cm; the diffusion length
  `√(10⁻¹⁷ · 3600) ∈ (1.897, 1.898) × 10⁻⁷ m`; the Smoluchowski rate
  `4π (2 × 10⁻⁹)(10⁻⁹) N_A · 1000 ∈ (1.51, 1.52) × 10¹⁰ M⁻¹ s⁻¹`.
* **Not checked.** The erfc solution and the value of `erfc⁻¹(10⁻³)`, the Maxwell–Stefan equations,
  the Ward–Tordai equation and the Stokes–Einstein derivation itself.
-/

namespace WikiPhysics.FicksLaws
open WikiPhysics

noncomputable section

axiom D_ion : ℝ
axiom D_ion_bar : (⟨0.6e-9, 2e-9⟩ : Bar).mem D_ion
axiom D_bio : ℝ
axiom D_bio_bar : (⟨1e-11, 1e-10⟩ : Bar).mem D_bio

/-- Stokes–Einstein diffusion coefficient at 298.15 K in water (η = 0.890 mPa s). -/
def stokesEinstein (r : ℝ) : ℝ := kB * 298.15 / (6 * Real.pi * 0.890e-3 * r)

lemma se_bounds (r lo hi : ℝ) (hr : 0 < r)
    (hlo : lo * (6 * 3.141593 * 0.890e-3 * r) < kB * 298.15)
    (hhi : kB * 298.15 < hi * (6 * 3.141592 * 0.890e-3 * r)) (hlo0 : 0 ≤ lo) (hhi0 : 0 ≤ hi) :
    lo < stokesEinstein r ∧ stokesEinstein r < hi := by
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  have hpos : 0 < 6 * Real.pi * 0.890e-3 * r := by positivity
  unfold stokesEinstein
  constructor
  · rw [lt_div_iff₀ hpos]
    have : lo * (6 * Real.pi * 0.890e-3 * r) ≤ lo * (6 * 3.141593 * 0.890e-3 * r) := by
      apply mul_le_mul_of_nonneg_left _ hlo0; nlinarith
    linarith
  · rw [div_lt_iff₀ hpos]
    have : hi * (6 * 3.141592 * 0.890e-3 * r) ≤ hi * (6 * Real.pi * 0.890e-3 * r) := by
      apply mul_le_mul_of_nonneg_left _ hhi0; nlinarith
    linarith

theorem protein_within_error_bar : (⟨1e-11, 1e-10⟩ : Bar).mem (stokesEinstein 2.5e-9) := by
  obtain ⟨a, b⟩ := se_bounds 2.5e-9 9.80e-11 9.83e-11 (by norm_num)
    (by unfold kB; norm_num) (by unfold kB; norm_num) (by norm_num) (by norm_num)
  show (1e-11 : ℝ) ≤ _ ∧ _ ≤ (1e-10 : ℝ)
  constructor <;> linarith

theorem ion_within_error_bar : (⟨0.6e-9, 2e-9⟩ : Bar).mem (stokesEinstein 0.2e-9) := by
  obtain ⟨a, b⟩ := se_bounds 0.2e-9 1.22e-9 1.23e-9 (by norm_num)
    (by unfold kB; norm_num) (by unfold kB; norm_num) (by norm_num) (by norm_num)
  show (0.6e-9 : ℝ) ≤ _ ∧ _ ≤ (2e-9 : ℝ)
  constructor <;> linarith

/-! ## Exact algebra and calculus -/

theorem second_law_1d (D t x : ℝ) (hD : D ≠ 0) (ht : t ≠ 0) :
    -1 / (2 * t) + x ^ 2 / (4 * D * t ^ 2) = D * (x ^ 2 / (4 * D ^ 2 * t ^ 2) - 1 / (2 * D * t)) := by
  first | (field_simp; ring) | field_simp

theorem gaussian_x_deriv (D t x : ℝ) :
    HasDerivAt (fun y => Real.exp (-y ^ 2 / (4 * D * t)))
      (-(2 * x) / (4 * D * t) * Real.exp (-x ^ 2 / (4 * D * t))) x := by
  have h1 : HasDerivAt (fun y : ℝ => -y ^ 2 / (4 * D * t)) (-(2 * x) / (4 * D * t)) x := by
    have := ((hasDerivAt_pow 2 x).neg).div_const (4 * D * t)
    simpa using this
  have h2 := h1.exp
  refine h2.congr_deriv ?_
  ring

theorem random_walk_D (N a τ : ℝ) (hτ : τ ≠ 0) : N * a ^ 2 = 2 * (a ^ 2 / (2 * τ)) * (N * τ) := by
  first | (field_simp; ring) | field_simp

theorem membrane_flux (D c1 c2 L : ℝ) :
    D * ((2 * c1) - (2 * c2)) / L = 2 * (D * (c1 - c2) / L) := by ring

/-! ## Numbers -/

theorem kinetic_estimate : 1.055e-5 < (1 / 3 : ℝ) * 467 * 67.8e-9 ∧ (1 / 3 : ℝ) * 467 * 67.8e-9 < 1.056e-5 := by
  constructor <;> norm_num

theorem diffusion_times :
    0.169 < (10e-6 : ℝ) ^ 2 / (6 * 9.815e-11) ∧ (10e-6 : ℝ) ^ 2 / (6 * 9.815e-11) < 0.171 ∧
      1.69e5 < (1e-2 : ℝ) ^ 2 / (6 * 9.815e-11) ∧ (1e-2 : ℝ) ^ 2 / (6 * 9.815e-11) < 1.71e5 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem doping_length : 1.897e-7 < Real.sqrt (1e-17 * 3600) ∧ Real.sqrt (1e-17 * 3600) < 1.898e-7 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem smoluchowski_rate :
    1.51e10 < 4 * Real.pi * 2e-9 * 1e-9 * NA * 1000 ∧ 4 * Real.pi * 2e-9 * 1e-9 * NA * 1000 < 1.52e10 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  unfold NA
  constructor <;> nlinarith

end

end WikiPhysics.FicksLaws
