import WikiPhysics.Basic

/-!
# Hyperhydrogen (היפר-מימן)

* **Experimental axioms.**
  - Hypertriton lifetime, ALICE 2023 (PRL 131, 102302): 253 ± 11 (stat) ± 6 (syst) ps.
    The bar ±12.5 ps is **our** quadrature combination √(11² + 6²) = √157 ≈ 12.53, rounded.
  - Free Λ lifetime (PDG): 261.7 ± 1.0 ps.
* **Theory.** For a weakly bound Λ (B_Λ ≈ 0.1 MeV, halo radius ≈ 10 fm) the hypertriton
  should live about as long as a free Λ. `weak_binding_within_error_bar` proves that every
  value in the free-Λ bar lies inside the ALICE bar; `short_lifetime_outside_error_bar`
  shows that the old "puzzle" value 180 ps lies outside it.
* **Halo size (exact algebra).** For `u = e^{-κr}` normalised, `⟨r²⟩ = 2κ · 2/(2κ)³ = 1/(2κ²)`;
  with μ = 699.56 MeV, B = 0.13 MeV: `κ = √(2μB)/ħc ∈ (0.0683, 0.0685) fm⁻¹`.
* **Two-body decay.** `Q = 2991.296 − 0.13 − 2808.391 − 139.570 = 43.205 MeV`.
-/

namespace WikiPhysics.Hyperhydrogen

axiom tau_hypertriton : ℝ
axiom tau_hypertriton_bar : (pm 253 12.5).mem tau_hypertriton
axiom tau_Lambda : ℝ
axiom tau_Lambda_bar : (pm 261.7 1.0).mem tau_Lambda

theorem weak_binding_within_error_bar (x : ℝ) (hx : (pm 261.7 1.0).mem x) :
    (pm 253 12.5).mem x := by
  obtain ⟨h1, h2⟩ := hx
  simp only [pm] at h1 h2 ⊢
  constructor <;> linarith

theorem free_lambda_in_alice_bar : (pm 253 12.5).mem tau_Lambda :=
  weak_binding_within_error_bar tau_Lambda tau_Lambda_bar

theorem short_lifetime_outside_error_bar : ¬ (pm 253 12.5).mem 180 := by
  simp only [pm, Bar.mem]; norm_num

/-- √(11² + 6²) = √157 lies between 12.5 and 12.6 (we round to 12.5). -/
theorem quadrature : (12.5:ℝ) ^ 2 < 11 ^ 2 + 6 ^ 2 ∧ (11:ℝ) ^ 2 + 6 ^ 2 < 12.6 ^ 2 := by norm_num

theorem mean_r_sq (κ : ℝ) (hκ : κ ≠ 0) : 2 * κ * (2 / (2 * κ) ^ 3) = 1 / (2 * κ ^ 2) := by
  first
  | (field_simp; ring)
  | field_simp

theorem kappa_bounds :
    (0.0683:ℝ) < Real.sqrt (2 * 699.56 * 0.13) / 197.327 ∧
    Real.sqrt (2 * 699.56 * 0.13) / 197.327 < (0.0685:ℝ) := by
  constructor
  · rw [lt_div_iff₀ (by norm_num), Real.lt_sqrt (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num), Real.sqrt_lt' (by norm_num)]; norm_num

theorem q_value : (2991.296:ℝ) - 0.13 - 2808.391 - 139.570 = 43.205 := by norm_num

end WikiPhysics.Hyperhydrogen
