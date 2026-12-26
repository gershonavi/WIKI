import WikiPhysics.Basic

/-!
# Reduced heat δQ/T and the Clausius equality and inequality (כמות חום מצומצמת)

* **Experimental input.** The mean specific heat of liquid water between 20 °C and 80 °C,
  `c_w ∈ [4177, 4198] J/(kg K)`. This interval is **our** bar: it spans the tabulated values of
  `c_p` of water over that range (about 4.178 to 4.197 kJ/(kg K)); it is not a published
  uncertainty. It is used only in the mixing example.
  **No experimental axiom is compared with a prediction:** the Clausius relations are laws, and
  the article's examples are textbook calculations, not measurements of entropy production.
* **Exactness test.** For an ideal gas `δQ = n C_V dT + (nRT/V) dV`: the coefficient `nRT/V`
  has `∂/∂T = nR/V ≠ 0` while `∂(n C_V)/∂V = 0` (not exact); after dividing by `T` both cross
  derivatives vanish (`dN_dT`, `dNT_dT`).
* **Carnot.** With `Q₁ = nR L T₁`, `Q₂ = nR L T₂` (same log of volume ratio on both
  isotherms) the reduced heats cancel (`carnot_reduced_zero`); the adiabat relations
  `T₁ x = T₂ y`, `T₁ u = T₂ w` force `x/u = y/w` (`adiabat_ratio`).
  Numbers: 1 mol, 500 K / 300 K, ratio 2: `Q₁ ∈ (2881.57, 2881.58)` J, `Q₂ ∈ (1728.94, 1728.95)` J,
  `Q/T = R ln 2 ∈ (5.7631, 5.7632)` J/K (also the free-expansion entropy).
* **Clausius inequality, two reservoirs.** If `η ≤ 1 - T₂/T₁` then `Q₁/T₁ - Q₁(1-η)/T₂ ≤ 0`
  (`clausius_two_reservoirs`). Worked numbers: η = 0.3 gives −1/3 J/K and lost work 100 J;
  conduction of 1000 J from 500 K to 300 K generates 4/3 J/K.
* **One heating step obeys the inequality.** For any `T₁, T₂ > 0`,
  `mc(T₂ - T₁)/T₂ ≤ mc ln(T₂/T₁)` (`step_clausius`): the reduced heat delivered by a bath at the
  final temperature never exceeds the entropy change. The staged sums for N = 1, 2, 3 are checked.
* **Mixing.** `ln(T_f²/(T_h T_c)) > 0` whenever `T_f` is the arithmetic mean of unequal
  `T_h, T_c` (`mix_positive`); for 1 kg at 80 °C + 1 kg at 20 °C, `ΔS ∈ (35.9, 36.6)` J/K
  using the `c_w` bar (`mix_entropy_bounds`).
* **Not checked.** The strip decomposition of a general cycle, the auxiliary-engine proof of
  `∮δQ/T ≤ 0` for many reservoirs (only its two-reservoir core is proved), the value 779.5 J/K
  of the continuous heating integral, and Carathéodory's theorem.
-/

namespace WikiPhysics.ReducedHeat
open WikiPhysics

noncomputable section

/-! ## Exactness test for an ideal gas -/

/-- `∂/∂T (n R T / V) = n R / V`: the cross derivative of `δQ` does not vanish. -/
theorem dN_dT (n Rg V T : ℝ) : HasDerivAt (fun T => n * Rg * T / V) (n * Rg / V) T := by
  have := ((hasDerivAt_id' T).const_mul (n * Rg)).div_const V
  convert this using 1 <;> first | ring | simp

/-- After dividing by `T`, the coefficient `n R / V` is independent of `T`. -/
theorem dNT_dT (n Rg V T : ℝ) : HasDerivAt (fun _ : ℝ => n * Rg / V) 0 T :=
  hasDerivAt_const T _

/-- `n R T / V` divided by `T` is `n R / V`. -/
theorem divide_by_T (n Rg V T : ℝ) (hT : T ≠ 0) : n * Rg * T / V / T = n * Rg / V := by
  first | (field_simp; ring) | field_simp

/-! ## Carnot cycle -/

/-- Reduced heats of the two isotherms cancel. -/
theorem carnot_reduced_zero (n Rg L T1 T2 : ℝ) (h1 : T1 ≠ 0) (h2 : T2 ≠ 0) :
    n * Rg * L * T1 / T1 - n * Rg * L * T2 / T2 = 0 := by
  first | (field_simp; ring) | field_simp | (rw [mul_div_cancel_right₀ _ h1, mul_div_cancel_right₀ _ h2]; ring)

/-- Adiabats: `T₁ x = T₂ y` and `T₁ u = T₂ w` give `x / u = y / w`
(`x = V_B^(γ-1)`, `y = V_C^(γ-1)`, `u = V_A^(γ-1)`, `w = V_D^(γ-1)`). -/
theorem adiabat_ratio (T1 T2 x y u w : ℝ) (hu : u ≠ 0) (hw : w ≠ 0) (hT2 : T2 ≠ 0)
    (h1 : T1 * x = T2 * y) (h2 : T1 * u = T2 * w) : x / u = y / w := by
  rw [div_eq_div_iff hu hw]
  apply mul_left_cancel₀ hT2
  linear_combination u * h1 - x * h2

theorem Q1_bounds : (2881.57 : ℝ) < R * 500 * Real.log 2 ∧ R * 500 * Real.log 2 < 2881.58 := by
  have a := Real.log_two_gt_d9
  have b := Real.log_two_lt_d9
  unfold R kB NA
  constructor <;> nlinarith

theorem Q2_bounds : (1728.94 : ℝ) < R * 300 * Real.log 2 ∧ R * 300 * Real.log 2 < 1728.95 := by
  have a := Real.log_two_gt_d9
  have b := Real.log_two_lt_d9
  unfold R kB NA
  constructor <;> nlinarith

/-- `Q/T = R ln 2`, the same number as the entropy of a free doubling of volume. -/
theorem RlogTwo_bounds : (5.7631 : ℝ) < R * Real.log 2 ∧ R * Real.log 2 < 5.7632 := by
  have a := Real.log_two_gt_d9
  have b := Real.log_two_lt_d9
  unfold R kB NA
  constructor <;> nlinarith

theorem carnot_efficiency : (1 : ℝ) - 300 / 500 = 0.4 := by norm_num

/-! ## Clausius inequality for two reservoirs -/

theorem clausius_two_reservoirs (Q1 T1 T2 η : ℝ) (hT2 : 0 < T2) (hlt : T2 < T1) (hQ : 0 < Q1)
    (hη : η ≤ 1 - T2 / T1) : Q1 / T1 - Q1 * (1 - η) / T2 ≤ 0 := by
  have hT1 : 0 < T1 := by linarith
  have h4 : T2 / T1 ≤ 1 - η := by linarith
  have h3 : T2 ≤ (1 - η) * T1 := by rwa [div_le_iff₀ hT1] at h4
  have key : Q1 / T1 ≤ Q1 * (1 - η) / T2 := by
    rw [div_le_div_iff₀ hT1 hT2]
    nlinarith [mul_le_mul_of_nonneg_left h3 hQ.le]
  linarith

theorem engine_03 : (1000 : ℝ) / 500 - 700 / 300 = -1 / 3 := by norm_num
theorem engine_03_lost_work : (300 : ℝ) * (700 / 300 - 1000 / 500) = 100 := by norm_num
theorem engine_05_forbidden : (0 : ℝ) < 1000 / 500 - 500 / 300 := by norm_num
theorem conduction_generated : (1000 : ℝ) / 300 - 1000 / 500 = 4 / 3 := by norm_num
theorem conduction_lost_work : (300 : ℝ) * (4 / 3) = 1000 * (1 - 300 / 500) := by norm_num

/-! ## One heating step and staged heating -/

/-- Heating (or cooling) from `T₁` to `T₂` in contact with a bath at `T₂`: the reduced heat
`mc(T₂ - T₁)/T₂` never exceeds the entropy change `mc ln(T₂/T₁)`. -/
theorem step_clausius (mc T1 T2 : ℝ) (hm : 0 < mc) (h1 : 0 < T1) (h2 : 0 < T2) :
    mc * (T2 - T1) / T2 ≤ mc * Real.log (T2 / T1) := by
  have hx : 0 < T2 / T1 := div_pos h2 h1
  have l := Real.one_sub_inv_le_log_of_pos hx
  have e : (T2 / T1)⁻¹ = T1 / T2 := by rw [inv_div]
  rw [e] at l
  have h2' : T2 ≠ 0 := h2.ne'
  have e2 : mc * (T2 - T1) / T2 = mc * (1 - T1 / T2) := by
    first | (field_simp; ring) | field_simp
  rw [e2]
  exact mul_le_mul_of_nonneg_left l hm.le

/-- Staged sums for 1 kg of water, c = 4186 J/(kg K), 20 °C → 80 °C. -/
theorem staged_N1 : (711.1 : ℝ) < 4186 * 60 / 353.15 ∧ (4186 * 60 / 353.15 : ℝ) < 711.3 := by
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

theorem term_bounds (q T lo hi : ℝ) (hT : 0 < T) (h1 : lo * T < q) (h2 : q < hi * T) :
    lo < q / T ∧ q / T < hi := by
  constructor
  · rw [lt_div_iff₀ hT]; exact h1
  · rw [div_lt_iff₀ hT]; exact h2

theorem staged_N2 :
    (744.1 : ℝ) < 4186 * 30 / 323.15 + 4186 * 30 / 353.15 ∧
    (4186 * 30 / 323.15 + 4186 * 30 / 353.15 : ℝ) < 744.3 := by
  obtain ⟨a1, a2⟩ := term_bounds (4186 * 30) 323.15 388.60 388.62 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨b1, b2⟩ := term_bounds (4186 * 30) 353.15 355.59 355.61 (by norm_num) (by norm_num) (by norm_num)
  constructor <;> linarith

theorem staged_N3 :
    (755.6 : ℝ) < 4186 * 20 / 313.15 + 4186 * 20 / 333.15 + 4186 * 20 / 353.15 ∧
    (4186 * 20 / 313.15 + 4186 * 20 / 333.15 + 4186 * 20 / 353.15 : ℝ) < 755.8 := by
  obtain ⟨a1, a2⟩ := term_bounds (4186 * 20) 313.15 267.34 267.36 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨b1, b2⟩ := term_bounds (4186 * 20) 333.15 251.29 251.31 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨c1, c2⟩ := term_bounds (4186 * 20) 353.15 237.06 237.08 (by norm_num) (by norm_num) (by norm_num)
  constructor <;> linarith

/-! ## Mixing hot and cold water -/

/-- Mean specific heat of water, 20–80 °C, J/(kg K). -/
axiom c_w : ℝ
/-- **Our** bar spanning the tabulated values over the range. -/
axiom c_w_bar : (4177 : ℝ) ≤ c_w ∧ c_w ≤ 4198

def Th : ℝ := 353.15
def Tc : ℝ := 293.15
def Tf : ℝ := 323.15

theorem Tf_mean : Tf = (Th + Tc) / 2 := by unfold Tf Th Tc; norm_num

/-- The two logarithms combine into one. -/
theorem log_combine : Real.log (Tf / Th) + Real.log (Tf / Tc) = Real.log (Tf ^ 2 / (Th * Tc)) := by
  have hx : Tf / Th ≠ 0 := by unfold Tf Th; norm_num
  have hy : Tf / Tc ≠ 0 := by unfold Tf Tc; norm_num
  rw [← Real.log_mul hx hy]
  congr 1
  unfold Tf Th Tc; norm_num

/-- Arithmetic mean squared exceeds the product: mixing always creates entropy. -/
theorem mix_positive (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) :
    0 < Real.log (((a + b) / 2) ^ 2 / (a * b)) := by
  apply Real.log_pos
  have hab : 0 < a * b := mul_pos ha hb
  rw [lt_div_iff₀ hab]
  have hd : a - b ≠ 0 := sub_ne_zero.mpr hne
  have hsq : 0 < (a - b) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hd))
  nlinarith

theorem logmix_bounds :
    (0.0086185 : ℝ) < Real.log (Tf ^ 2 / (Th * Tc)) ∧ Real.log (Tf ^ 2 / (Th * Tc)) < 0.0086936 := by
  have hx : 0 < Tf ^ 2 / (Th * Tc) := by unfold Tf Th Tc; norm_num
  have u := Real.log_le_sub_one_of_pos hx
  have l := Real.one_sub_inv_le_log_of_pos hx
  have e1 : Tf ^ 2 / (Th * Tc) - 1 < 0.0086936 := by unfold Tf Th Tc; norm_num
  have e2 : (0.0086185 : ℝ) < 1 - (Tf ^ 2 / (Th * Tc))⁻¹ := by unfold Tf Th Tc; norm_num
  constructor <;> linarith

theorem mix_entropy_bounds :
    (35.9 : ℝ) < c_w * Real.log (Tf ^ 2 / (Th * Tc)) ∧
    c_w * Real.log (Tf ^ 2 / (Th * Tc)) < 36.6 := by
  obtain ⟨l1, l2⟩ := logmix_bounds
  obtain ⟨c1, c2⟩ := c_w_bar
  have hL : 0 < Real.log (Tf ^ 2 / (Th * Tc)) := by linarith
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr c1) hL.le]
  · nlinarith [mul_nonneg (sub_nonneg.mpr c2) hL.le]

end

end WikiPhysics.ReducedHeat
