import WikiPhysics.Basic

/-!
# Entropy (statistical thermodynamics)

Checks for the Hebrew article "אנטרופיה (תרמודינמיקה סטטיסטית)":

* 100 coins: `C(100, 50) = 100 891 344 545 564 193 334 812 497 256 ≈ 1.009 × 10²⁹`;
* the Gibbs entropy of a uniform distribution over `n` states is `ln n` (Boltzmann's formula);
  two equally likely states give `ln 2`;
* two-level system in the canonical ensemble: `-Σ pᵢ ln pᵢ = ln Z + β ε p₁`, i.e.
  `S = k(ln Z + β⟨E⟩)`;
* Sackur–Tetrode: at fixed `T` and `P` the molar entropy of a monatomic ideal gas grows as
  `(3/2) R ln M`. The tabulated standard entropies of helium and xenon (CODATA key values) and
  their atomic masses are axioms with error bars; the predicted difference
  `(3/2) R ln(M_Xe/M_He)` agrees with the measured `S°(Xe) - S°(He)` to within 0.015 J/(mol K);
* Pauling's residual entropy of ice `R ln(3/2)` lies inside the measured `3.43 ± 0.21 J/(mol K)`
  (Giauque & Stout 1936);
* the zero-point energy `hν/2` of an oscillator is positive.
-/

namespace WikiPhysics.EntropyStatistical

open WikiPhysics

/-! ## Coins -/

theorem coins_100 : Nat.choose 100 50 = 100891344545564193334812497256 := by
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]
  rfl

theorem coins_order : (1.008e29 : ℝ) < 100891344545564193334812497256 ∧
    (100891344545564193334812497256 : ℝ) < 1.009e29 := by
  constructor <;> norm_num

/-! ## Gibbs → Boltzmann -/

theorem gibbs_uniform (n : ℕ) (hn : 0 < n) :
    -(∑ _i : Fin n, (1 / (n : ℝ)) * Real.log (1 / (n : ℝ))) = Real.log n := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_div, Real.log_inv]
  field_simp

theorem gibbs_two : -((1 / 2 : ℝ) * Real.log (1 / 2) + (1 / 2) * Real.log (1 / 2)) = Real.log 2 := by
  rw [one_div, Real.log_inv]; ring

/-! ## Two-level system, canonical ensemble -/

/-- With `b = βε`, `Z = 1 + e^{-b}`, `p₀ = 1/Z`, `p₁ = e^{-b}/Z`:
`-p₀ ln p₀ - p₁ ln p₁ = ln Z + b p₁`. -/
theorem two_level (b : ℝ) :
    let Z := 1 + Real.exp (-b)
    -((1 / Z) * Real.log (1 / Z) + (Real.exp (-b) / Z) * Real.log (Real.exp (-b) / Z)) =
      Real.log Z + b * (Real.exp (-b) / Z) := by
  intro Z
  have hE : 0 < Real.exp (-b) := Real.exp_pos _
  have hZ : 0 < Z := by show 0 < 1 + Real.exp (-b); positivity
  rw [Real.log_div one_ne_zero hZ.ne', Real.log_div hE.ne' hZ.ne', Real.log_one, Real.log_exp]
  have hsum : 1 / Z + Real.exp (-b) / Z = 1 := by
    rw [div_add_div_same]; exact div_self hZ.ne'
  linear_combination (Real.log Z) * hsum

/-! ## Sackur–Tetrode: mass dependence for He and Xe -/

/-- Standard molar entropy of helium at 298.15 K and 1 bar, J/(mol K). -/
axiom S_He : ℝ
/-- CODATA key values: 126.153 ± 0.002 J/(mol K). -/
axiom S_He_bar : (pm 126.153 0.002).mem S_He
/-- Standard molar entropy of xenon at 298.15 K and 1 bar, J/(mol K). -/
axiom S_Xe : ℝ
/-- CODATA key values: 169.685 ± 0.003 J/(mol K). -/
axiom S_Xe_bar : (pm 169.685 0.003).mem S_Xe
/-- Standard atomic weight of helium. -/
axiom M_He : ℝ
axiom M_He_bar : (pm 4.002602 0.000002).mem M_He
/-- Standard atomic weight of xenon. -/
axiom M_Xe : ℝ
axiom M_Xe_bar : (pm 131.293 0.006).mem M_Xe

/-- The Sackur–Tetrode mass term `(3/2) R ln(M_Xe/M_He)` reproduces `S°(Xe) - S°(He)`. -/
theorem sackur_tetrode_mass_within_error_bar :
    |3 / 2 * R * Real.log (M_Xe / M_He) - (S_Xe - S_He)| < 0.015 := by
  obtain ⟨a1, a2⟩ := S_He_bar
  obtain ⟨b1, b2⟩ := S_Xe_bar
  obtain ⟨c1, c2⟩ := M_He_bar
  obtain ⟨d1, d2⟩ := M_Xe_bar
  simp only [pm] at a1 a2 b1 b2 c1 c2 d1 d2
  have hHe : 0 < M_He := by linarith
  have q1 : 32.8003 < M_Xe / M_He := by
    rw [lt_div_iff₀ hHe]; nlinarith
  have q2 : M_Xe / M_He < 32.8035 := by
    rw [div_lt_iff₀ hHe]; nlinarith
  set q := M_Xe / M_He with hq
  set x := q / 32 with hx
  have hx0 : 0 < x := by rw [hx]; linarith
  have hsplit : Real.log q = 5 * Real.log 2 + Real.log x := by
    have : q = 2 ^ 5 * x := by rw [hx]; ring
    rw [this, Real.log_mul (by norm_num) hx0.ne', Real.log_pow]; push_cast; ring
  have l1 : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hx0
  have l2 : 1 - x⁻¹ ≤ Real.log x := Real.one_sub_inv_le_log_of_pos hx0
  have x1 : 1.025009 < x := by rw [hx]; linarith
  have x2 : x < 1.02511 := by rw [hx]; linarith
  have inv1 : x⁻¹ < 1 / 1.025009 := by
    rw [← one_div]; exact one_div_lt_one_div_of_lt (by norm_num) x1
  have lx1 : 0.0243 < Real.log x := by
    have : (1 : ℝ) / 1.025009 < 0.97561 := by norm_num
    linarith
  have lx2 : Real.log x < 0.02511 := by linarith
  have t1 := Real.log_two_gt_d9
  have t2 := Real.log_two_lt_d9
  have hR : R = 8.31446261815324 := by norm_num [R, kB, NA]
  rw [hsplit, hR, abs_sub_lt_iff]
  constructor <;> nlinarith

/-! ## Residual entropy of ice -/

/-- Pauling: `R ln(3/2)` lies inside Giauque & Stout's `3.43 ± 0.21 J/(mol K)`. -/
theorem pauling_within_error_bar : (pm 3.43 0.21).mem (R * Real.log (3 / 2)) := by
  -- 2 ln(3/2) = ln 2 + ln(9/8), and 1 - 8/9 ≤ ln(9/8) ≤ 1/8
  have h98 : Real.log ((3 / 2 : ℝ) ^ 2) = Real.log 2 + Real.log (9 / 8) := by
    rw [← Real.log_mul (x := 2) (y := 9 / 8) (by norm_num) (by norm_num)]; norm_num
  rw [Real.log_pow] at h98
  have u1 : Real.log (9 / 8 : ℝ) ≤ 9 / 8 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have u2 : 1 - (9 / 8 : ℝ)⁻¹ ≤ Real.log (9 / 8) := Real.one_sub_inv_le_log_of_pos (by norm_num)
  have t1 := Real.log_two_gt_d9
  have t2 := Real.log_two_lt_d9
  have hR : R = 8.31446261815324 := by norm_num [R, kB, NA]
  simp only [pm, Bar.mem]
  rw [hR]
  push_cast at h98
  norm_num at u2
  constructor <;> nlinarith

/-! ## Zero-point energy -/

theorem zero_point_pos (ν : ℝ) (hν : 0 < ν) : 0 < h * ν * (0 + 1 / 2) := by
  have h0 : (0 : ℝ) < h := by norm_num [h]
  nlinarith [mul_pos h0 hν]

end WikiPhysics.EntropyStatistical
