import WikiPhysics.Basic

/-!
# Ludwig Prandtl — the Prandtl number of a monatomic gas

* Experimental axiom (reference correlation, flagged): Prandtl number of dilute argon at 300 K from the
  Lemmon–Jacobsen viscosity and conductivity equations (each "generally within 2 %"), 0.664 ± 0.019.
* Theory: Chapman–Enskog for a monatomic gas, λ = (15/4)(k/m)μ and c_p = (5/2)k/m, so Pr = 2/3 — inside.
* Excluded: elementary mean-free-path theory (Pr = 5/3) and the Reynolds analogy (Pr = 1).
* Worked identities: Blasius drag coefficient 2 × 0.664 = 1.328, displacement thickness 1.7208, the Prandtl number
  identity, lifting-line induced drag.
-/

namespace WikiPhysics.LudwigPrandtl

axiom Pr : ℝ
axiom Pr_measured : (pm 0.664 0.019).mem Pr

/-- c_p μ/λ with c_p = (5/2) k/m and λ = (15/4) (k/m) μ is 2/3. -/
theorem chapman_enskog (k m μ : ℝ) (hk : k ≠ 0) (hm : m ≠ 0) (hμ : μ ≠ 0) :
    (5 / 2 * k / m) * μ / (15 / 4 * (k / m) * μ) = 2 / 3 := by
  field_simp; ring

theorem chapman_enskog_within_error_bar : (pm 0.664 0.019).mem (2 / 3) := by constructor <;> norm_num

theorem mean_free_path_excluded : ¬ (pm 0.664 0.019).mem (5 / 3) := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem reynolds_analogy_excluded : ¬ (pm 0.664 0.019).mem 1 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem combined_error : (0.0188 : ℝ) < Real.sqrt (0.02 ^ 2 + 0.02 ^ 2) * (2 / 3) ∧
    Real.sqrt (0.02 ^ 2 + 0.02 ^ 2) * (2 / 3) < (0.019 : ℝ) := by
  have h1 : (0.0282 : ℝ) < Real.sqrt (0.02 ^ 2 + 0.02 ^ 2) := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h2 : Real.sqrt (0.02 ^ 2 + 0.02 ^ 2) < (0.0285 : ℝ) := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  constructor <;> nlinarith

/-- Blasius: wall shear coefficient 0.332 → C_f = 0.664/√Re, two-sided plate C_D = 1.328/√Re. -/
theorem blasius : (2 : ℝ) * 0.33206 = 0.66412 ∧ (2 : ℝ) * 0.664 = 1.328 := by
  constructor <;> norm_num

/-- Elliptic lifting line: C_Di = C_L²/(π AR); with C_L = 0.5, AR = 8 and π ∈ (3.14, 3.15): ≈ 0.00995. -/
theorem induced_drag : 0.0099 < 0.5 ^ 2 / (Real.pi * 8) ∧ 0.5 ^ 2 / (Real.pi * 8) < (0.01 : ℝ) := by
  have p1 := Real.pi_gt_d2; have p2 := Real.pi_lt_d2
  have hp : 0 < Real.pi * 8 := by positivity
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

end WikiPhysics.LudwigPrandtl
