import WikiPhysics.Basic

/-!
# Ioffe effect (אפקט יופה)

No experimental axiom. The NaCl-like values (Young's modulus 40 GPa, surface energy 0.3 J/m²,
interatomic distance 0.28 nm) and the quoted strengths 4.5 MPa (dry) and 1.6 GPa (wet) are
input numbers.

Exact checks:
* Griffith energy per unit thickness `U(a) = 4aγ − πσ²a²/E`: `dU/da = 4γ − 2πσ²a/E` vanishes at
  `a* = 2Eγ/(πσ²)`, equivalently `σ_f² = 2Eγ/(πa)`;
* crack size implied by a strength σ: 4.5 MPa gives `a` between 0.37 and 0.38 mm; 1.6 GPa gives
  between 2.98 and 2.99 nm;
* ideal strength `√(Eγ/a₀)` between 6.5 and 6.6 GPa;
* strength ratio `1.6 GPa / 4.5 MPa` between 355 and 356.
-/

namespace WikiPhysics.IoffeEffect

open Real

theorem griffith_derivative (γ σ E a : ℝ) :
    HasDerivAt (fun x => 4 * x * γ - π * σ ^ 2 * x ^ 2 / E) (4 * γ - 2 * π * σ ^ 2 * a / E) a := by
  have h1 : HasDerivAt (fun x => 4 * x * γ) (4 * γ) a := by
    simpa using ((hasDerivAt_id a).const_mul 4).mul_const γ
  have h2 : HasDerivAt (fun x => π * σ ^ 2 * x ^ 2 / E) (π * σ ^ 2 * (2 * a) / E) a := by
    simpa using (((hasDerivAt_pow 2 a).const_mul (π * σ ^ 2)).div_const E)
  convert h1.sub h2 using 1
  ring

theorem griffith_critical (γ σ E a : ℝ) (hE : E ≠ 0) (hσ : σ ≠ 0) (ha : a ≠ 0)
    (h : a = 2 * E * γ / (π * σ ^ 2)) : 4 * γ - 2 * π * σ ^ 2 * a / E = 0 := by
  have hpi : π ≠ 0 := Real.pi_pos.ne'
  rw [h]; field_simp <;> ring

theorem dry_crack :
    0.37e-3 * (π * (4.5e6) ^ 2) < 2 * 4e10 * 0.3 ∧ (2 : ℝ) * 4e10 * 0.3 < 0.38e-3 * (π * (4.5e6) ^ 2) := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  constructor <;> nlinarith

theorem wet_crack :
    2.98e-9 * (π * (1.6e9) ^ 2) < 2 * 4e10 * 0.3 ∧ (2 : ℝ) * 4e10 * 0.3 < 2.99e-9 * (π * (1.6e9) ^ 2) := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  constructor <;> nlinarith

theorem ideal_strength :
    6.5e9 < Real.sqrt (4e10 * 0.3 / 2.8e-10) ∧ Real.sqrt (4e10 * 0.3 / 2.8e-10) < 6.6e9 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem strength_ratio : 355 * 4.5e6 < (1.6e9 : ℝ) ∧ (1.6e9 : ℝ) < 356 * 4.5e6 := by
  constructor <;> norm_num

end WikiPhysics.IoffeEffect
