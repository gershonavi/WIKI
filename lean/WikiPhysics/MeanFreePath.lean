import WikiPhysics.Basic

/-!
# Mean free path (דרך חופשית ממוצעת)

* **Measured value (axiom).** The mean free path of air at ambient conditions is given in the
  vacuum-range table of the English article as "64–68 nm". It is an axiom in the interval
  `[64, 68] nm`; the bar is that published range (it reflects different conventions for
  temperature and molecular diameter), not ours.
* **Theory vs experiment.**
  - `viscosity_mfp_within_error_bar`: the hard-sphere kinetic-theory relation
    `μ = ½ ρ v̄ ℓ` (Chapman–Enskog coefficient ≈ 0.499), solved for `ℓ` with the ideal gas law,
    gives `ℓ = (μ/p) √(π R T / 2)`. With the article's inputs `μ = 18.5 μPa s`, `p = 1 bar`,
    `R = 287 J/(kg K)`, `T = 298.15 K` this is in `(67.82, 67.84) nm`, inside the bar.
  - `third_rule_outside_error_bar`: the elementary rule `μ = ⅓ ρ v̄ ℓ` gives an `ℓ` 1.5 times
    larger, `> 101 nm`, outside the bar.
* **Exact calculus.** `beer_lambert_deriv`: `I(x) = I₀ e^{−x/ℓ}` solves `dI/dx = −I/ℓ`;
  `mean_path_antideriv`: `−(x + ℓ) e^{−x/ℓ}` is an antiderivative of `(x/ℓ) e^{−x/ℓ}`, the
  integrand of the mean free path (its values at 0 and ∞ give `ℓ`; the limit is not formalised).
  `suspension_formula`: `1/(nσ)` with `n = Φ/(πd³/6)`, `σ = Q π d²/4` equals `2d/(3ΦQ)`.
* **Numbers.** The hard-sphere diameter `d² = k_B T/(√2 π p ℓ) ∈ (1.365, 1.367) × 10⁻¹⁹ m²`
  for `ℓ = 67.83 nm`; the Drude relaxation time of copper `τ = m_e/(n e² ρ) ∈ (2.49, 2.50) × 10⁻¹⁴ s`
  with `n = 8.47 × 10²⁸ m⁻³`, `ρ = 1.68 × 10⁻⁸ Ω m` (textbook values, quoted as inputs) and the
  CODATA electron-mass bar; the mean chord `4V/S ∈ (4.21, 4.22) m` of a 10 × 8 × 4 m room;
  `ℓ` at `10⁻⁴ Pa` equal to `67.83 m`.
* **Not checked.** The √2 factor for a Maxwell gas (shown by simulation in the figure), the
  Chapman–Enskog coefficient itself, the gamma-ray attenuation values and the Fermi velocity of copper.
-/

namespace WikiPhysics.MeanFreePath
open WikiPhysics

noncomputable section

/-- Mean free path of ambient air, m. -/
axiom ell_air : ℝ
/-- Table of the English article: 64–68 nm. -/
axiom ell_air_bar : (⟨64e-9, 68e-9⟩ : Bar).mem ell_air

/-- `ℓ = (μ/p) √(π R T / 2)` from `μ = k ρ v̄ ℓ` with `k = 1/2`. -/
def viscMfp (mu p Rs T : ℝ) : ℝ := mu / p * Real.sqrt (Real.pi * Rs * T / 2)

lemma sqrt_bounds : 366.6 < Real.sqrt (Real.pi * 287 * 298.15 / 2) ∧
    Real.sqrt (Real.pi * 287 * 298.15 / 2) < 366.7 := by
  have hp1 := Real.pi_gt_d4
  have hp2 := Real.pi_lt_d4
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; nlinarith
  · rw [Real.sqrt_lt' (by norm_num)]; nlinarith

lemma visc_bounds : 67.82e-9 < viscMfp 18.5e-6 1e5 287 298.15 ∧
    viscMfp 18.5e-6 1e5 287 298.15 < 67.84e-9 := by
  obtain ⟨a, b⟩ := sqrt_bounds
  unfold viscMfp
  constructor <;> nlinarith

theorem viscosity_mfp_within_error_bar :
    (⟨64e-9, 68e-9⟩ : Bar).mem (viscMfp 18.5e-6 1e5 287 298.15) := by
  obtain ⟨a, b⟩ := visc_bounds
  unfold Bar.mem; constructor <;> linarith

/-- With the elementary coefficient `1/3` the same data give `ℓ' = 1.5 ℓ`. -/
theorem third_rule_outside_error_bar :
    ¬ (⟨64e-9, 68e-9⟩ : Bar).mem (1.5 * viscMfp 18.5e-6 1e5 287 298.15) := by
  obtain ⟨a, _⟩ := visc_bounds
  unfold Bar.mem
  rintro ⟨_, h⟩
  have h' : 1.5 * viscMfp 18.5e-6 1e5 287 298.15 ≤ 68e-9 := h
  linarith

/-! ## Beer–Lambert -/

theorem beer_lambert_deriv (I0 l x : ℝ) :
    HasDerivAt (fun y => I0 * Real.exp (-y / l)) (-(I0 * Real.exp (-x / l)) / l) x := by
  have h1 : HasDerivAt (fun y => -y / l) (-1 / l) x := by
    simpa using ((hasDerivAt_id x).neg).div_const l
  have h2 := (h1.exp).const_mul I0
  refine h2.congr_deriv ?_
  ring

theorem mean_path_antideriv (l x : ℝ) (hl : l ≠ 0) :
    HasDerivAt (fun y => -(y + l) * Real.exp (-y / l)) (x / l * Real.exp (-x / l)) x := by
  have h1 : HasDerivAt (fun y => -y / l) (-1 / l) x := by
    simpa using ((hasDerivAt_id x).neg).div_const l
  have h0 : HasDerivAt (fun y => -(y + l)) (-1) x := ((hasDerivAt_id x).add_const l).neg
  have h2 := h0.mul h1.exp
  refine h2.congr_deriv ?_
  first | (field_simp; ring) | field_simp | ring

theorem suspension_formula (d Φ Q : ℝ) (hd : d ≠ 0) (hΦ : Φ ≠ 0) (hQ : Q ≠ 0) :
    1 / ((Φ / (Real.pi * d ^ 3 / 6)) * (Q * Real.pi * d ^ 2 / 4)) = 2 * d / (3 * Φ * Q) := by
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-! ## Numbers -/

theorem hard_sphere_diameter_sq :
    1.365e-19 < kB * 298.15 / (Real.sqrt 2 * Real.pi * 1e5 * 67.83e-9) ∧
      kB * 298.15 / (Real.sqrt 2 * Real.pi * 1e5 * 67.83e-9) < 1.367e-19 := by
  have hp1 := Real.pi_gt_d4
  have hp2 := Real.pi_lt_d4
  have hs1 : (1.4142 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs2 : Real.sqrt 2 < 1.4143 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hlo : 1.4142 * 3.1415 < Real.sqrt 2 * Real.pi := by nlinarith
  have hhi : Real.sqrt 2 * Real.pi < 1.4143 * 3.1416 := by nlinarith
  have hpos : 0 < Real.sqrt 2 * Real.pi * 1e5 * 67.83e-9 := by positivity
  unfold kB
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

theorem copper_tau :
    2.49e-14 < m_e / (8.47e28 * e ^ 2 * 1.68e-8) ∧ m_e / (8.47e28 * e ^ 2 * 1.68e-8) < 2.50e-14 := by
  obtain ⟨m1, m2⟩ := m_e_bar
  have hpos : (0 : ℝ) < 8.47e28 * e ^ 2 * 1.68e-8 := by unfold e; norm_num
  constructor
  · rw [lt_div_iff₀ hpos]; unfold e; nlinarith
  · rw [div_lt_iff₀ hpos]; unfold e; nlinarith

theorem room_chord : 4.21 < (4 : ℝ) * 320 / 304 ∧ (4 : ℝ) * 320 / 304 < 4.22 := by
  constructor <;> norm_num

theorem vacuum_scaling : (67.83e-9 : ℝ) * 1e5 / 1e-4 = 67.83 := by norm_num

end

end WikiPhysics.MeanFreePath
