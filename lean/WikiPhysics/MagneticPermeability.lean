import WikiPhysics.Basic

/-!
# Magnetic permeability (פרמאביליות מגנטית)

* **Measured values (axioms).**
  - `mu0`: CODATA 2022, `μ₀ = 1.25663706127(20) × 10⁻⁶ N/A²` (published bar).
  - `muB`: the Bohr magneton, `9.27401 × 10⁻²⁴ J/T` with the bar `± 1 × 10⁻²⁹` (**our** bar,
    much wider than the CODATA uncertainty, covering the 2018 and 2022 adjustments).
  - `chiO2`: the molar susceptibility of gaseous O₂ at 293 K, tabulated (CRC) as
    `+3449 × 10⁻⁶ cm³/mol` in Gaussian units, i.e. `4π × 3449 × 10⁻¹² = 4.334 × 10⁻⁸ m³/mol` in SI.
    Bar `[4.20, 4.47] × 10⁻⁸ m³/mol` (≈ ±3 %), **ours**; the tabulated value is quoted from memory.
* **Theory vs experiment.**
  - `curie_triplet_within_error_bar`: the Curie law `χ_mol = μ₀ N_A g² S(S+1) μ_B² / (3 k_B T)`
    with `g = 2`, `S = 1` (the triplet ground state of O₂) gives `(4.28, 4.30) × 10⁻⁸ m³/mol`.
  - `curie_doublet_outside_error_bar`: with `S = 1/2` (`g² S(S+1) = 3`) the prediction is below
    `1.62 × 10⁻⁸`, far outside the bar.
* **Exact algebra.** `gap_formula`: equating `l/(μ₀ μ_eff A)` to the series reluctance
  `l/(μ₀ μ_r A) + g/(μ₀ A)` gives `μ_eff = μ_r/(1 + μ_r g/l)`; `chi_def`: `μ_r = 1 + χ` from
  `B = μ₀(H + χH)`; `spin_sum_one`: `Σ m² = J(J+1)(2J+1)/3` for `J = 1`;
  `loss_power`: `(ω/2) μ₀ μ'' H₀² = π f μ₀ μ'' H₀²`.
* **Numbers.** `μ_eff = 5000/26 ∈ (192.3, 192.31)`; the inductances `μ₀ μ_r N² A / l` for the
  gapped (≈ 1.21 mH) and ungapped (≈ 31.4 mH) core; `μ₀ ρ g / |χ| ∈ (1369, 1371) T²/m` for water
  with `χ = −9.0 × 10⁻⁶`.
* **Not checked.** The B–H curve of iron, skin-depth values, the table of materials, the
  Brillouin-function derivation of the Curie law (only its sum identity for `J = 1` is checked).
-/

namespace WikiPhysics.MagneticPermeability
open WikiPhysics

noncomputable section

/-- Vacuum permeability (N/A²). -/
axiom mu0 : ℝ
/-- CODATA 2022 bar. -/
axiom mu0_bar : (pm 1.25663706127e-6 0.00000000020e-6).mem mu0

/-- Bohr magneton (J/T). -/
axiom muB : ℝ
/-- `9.27401e-24 ± 1e-29` (our wide bar). -/
axiom muB_bar : (pm 9.27401e-24 1e-29).mem muB

/-- Molar susceptibility of O₂ gas at 293 K (m³/mol, SI). -/
axiom chiO2 : ℝ
/-- `[4.20, 4.47] × 10⁻⁸` (our bar, ≈ ±3 %). -/
axiom chiO2_bar : (⟨4.20e-8, 4.47e-8⟩ : Bar).mem chiO2

/-- Curie law, molar susceptibility, with `p2 = g² S(S+1)`. -/
def curie (p2 T : ℝ) : ℝ := mu0 * NA * p2 * muB ^ 2 / (3 * kB * T)

lemma prod_bounds : 1.2566370e-6 * 9.27399e-24 ^ 2 < mu0 * muB ^ 2 ∧
    mu0 * muB ^ 2 < 1.2566371e-6 * 9.27403e-24 ^ 2 := by
  obtain ⟨a1, a2⟩ := mu0_bar
  obtain ⟨b1, b2⟩ := muB_bar
  have hb1 : (9.27399e-24 : ℝ) ^ 2 < muB ^ 2 := sq_lt_sq' (by linarith) (by linarith)
  have hb2 : muB ^ 2 < (9.27403e-24 : ℝ) ^ 2 := sq_lt_sq' (by linarith) (by linarith)
  have hm1 : (1.2566370e-6 : ℝ) < mu0 := by linarith
  have hm2 : mu0 < (1.2566371e-6 : ℝ) := by linarith
  constructor
  · exact mul_lt_mul'' hm1 hb1 (by norm_num) (by norm_num)
  · exact mul_lt_mul'' hm2 hb2 (by linarith) (by positivity)

lemma curie_eq (p2 T : ℝ) : curie p2 T = NA * p2 / (3 * kB * T) * (mu0 * muB ^ 2) := by
  unfold curie; ring

theorem curie_triplet_within_error_bar : (⟨4.20e-8, 4.47e-8⟩ : Bar).mem (curie 8 293.15) := by
  obtain ⟨p1, p2⟩ := prod_bounds
  rw [curie_eq]
  have hk : (0 : ℝ) < NA * 8 / (3 * kB * 293.15) := by unfold NA kB; norm_num
  have l1 : NA * 8 / (3 * kB * 293.15) * (1.2566370e-6 * 9.27399e-24 ^ 2) <
      NA * 8 / (3 * kB * 293.15) * (mu0 * muB ^ 2) := mul_lt_mul_of_pos_left p1 hk
  have l2 : NA * 8 / (3 * kB * 293.15) * (mu0 * muB ^ 2) <
      NA * 8 / (3 * kB * 293.15) * (1.2566371e-6 * 9.27403e-24 ^ 2) := mul_lt_mul_of_pos_left p2 hk
  have e1 : (4.28e-8 : ℝ) < NA * 8 / (3 * kB * 293.15) * (1.2566370e-6 * 9.27399e-24 ^ 2) := by
    unfold NA kB; norm_num
  have e2 : NA * 8 / (3 * kB * 293.15) * (1.2566371e-6 * 9.27403e-24 ^ 2) < (4.30e-8 : ℝ) := by
    unfold NA kB; norm_num
  show (4.20e-8 : ℝ) ≤ _ ∧ _ ≤ (4.47e-8 : ℝ)
  constructor <;> linarith

theorem curie_doublet_outside_error_bar : ¬ (⟨4.20e-8, 4.47e-8⟩ : Bar).mem (curie 3 293.15) := by
  obtain ⟨_, p2⟩ := prod_bounds
  rw [curie_eq]
  have hk : (0 : ℝ) < NA * 3 / (3 * kB * 293.15) := by unfold NA kB; norm_num
  have l2 : NA * 3 / (3 * kB * 293.15) * (mu0 * muB ^ 2) <
      NA * 3 / (3 * kB * 293.15) * (1.2566371e-6 * 9.27403e-24 ^ 2) := mul_lt_mul_of_pos_left p2 hk
  have e2 : NA * 3 / (3 * kB * 293.15) * (1.2566371e-6 * 9.27403e-24 ^ 2) < (1.62e-8 : ℝ) := by
    unfold NA kB; norm_num
  rintro ⟨h, _⟩
  have h' : (4.20e-8 : ℝ) ≤ NA * 3 / (3 * kB * 293.15) * (mu0 * muB ^ 2) := h
  linarith

/-! ## Exact algebra -/

theorem chi_def (mu0' H χ : ℝ) : mu0' * (H + χ * H) = mu0' * (1 + χ) * H := by ring

theorem gap_formula (l g mr me : ℝ) (hl : 0 < l) (hg : 0 ≤ g) (hmr : 0 < mr) (hme : 0 < me)
    (h : l / me = l / mr + g) : me = mr / (1 + mr * g / l) := by
  have hl0 := hl.ne'
  have hme0 := hme.ne'
  have hmr0 := hmr.ne'
  have hme' : me = l / (l / mr + g) := by
    rw [← h]; field_simp
  rw [hme']
  first | (field_simp; ring) | field_simp

theorem spin_sum_one : ((-1 : ℝ) ^ 2 + 0 ^ 2 + 1 ^ 2) = 1 * (1 + 1) * (2 * 1 + 1) / 3 := by norm_num

theorem loss_power (f mu0' mu2 H0 : ℝ) :
    (2 * Real.pi * f) / 2 * mu0' * mu2 * H0 ^ 2 = Real.pi * f * mu0' * mu2 * H0 ^ 2 := by ring

/-! ## Numbers -/

theorem gap_value : 192.3 < (5000 : ℝ) / (1 + 5000 * 0.001 / 0.2) ∧
    (5000 : ℝ) / (1 + 5000 * 0.001 / 0.2) < 192.31 := by
  constructor <;> norm_num

/-- Gapped core: `μ_eff = 5000/26`, `N = 100`, `A = 10⁻⁴ m²`, `l = 0.2 m`. -/
theorem inductance_gapped :
    1.20e-3 < mu0 * 5000 * 10000 * 1e-4 / (26 * 0.2) ∧ mu0 * 5000 * 10000 * 1e-4 / (26 * 0.2) < 1.21e-3 := by
  obtain ⟨a1, a2⟩ := mu0_bar
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith

/-- Ungapped core, `μ_r = 5000`. -/
theorem inductance_ungapped :
    31.4e-3 < mu0 * 5000 * 10000 * 1e-4 / 0.2 ∧ mu0 * 5000 * 10000 * 1e-4 / 0.2 < 31.5e-3 := by
  obtain ⟨a1, a2⟩ := mu0_bar
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith

theorem levitation_field_gradient :
    1369 < mu0 * 1000 * 9.81 / 9.0e-6 ∧ mu0 * 1000 * 9.81 / 9.0e-6 < 1371 := by
  obtain ⟨a1, a2⟩ := mu0_bar
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith

end

end WikiPhysics.MagneticPermeability
