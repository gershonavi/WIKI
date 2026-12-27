import WikiPhysics.Basic

/-!
# Pressurized water reactor — כור מים בלחץ

* `pressurizer_within_error_bar`: the vapour pressure of water at 345 °C, from a straight line in ln P against 1/T through the
  normal boiling point and the critical point, agrees with the steam-table value 155 bar within 5 bar (**our** bar);
* `log_slope`, `optimum`, `undermoderated`: derivative of ln(p f) in the two-factor model, its zero, and its sign below the optimum;
* `optimum_no_boron`, `optimum_1000`, `optimum_2500`: the sign of a R² − b(1 + a R) brackets the optimum ratios;
* `flow`, `carnot`, `fuel_per_day`, `boron_per_water`, `decay_heat`: the worked numbers.

Cross-sections, enthalpies and the parameter b are inputs. The two-factor model is schematic; **not checked:** a real core
calculation, the decay-heat formula itself, Doppler feedback, or any safety claim.
-/

namespace WikiPhysics.PressurizedWaterReactor

open Real

noncomputable section

/-- ln(220.64 / 1.01325). -/
def L : ℝ := Real.log (220.64 / 1.01325)

/-- Fraction of the interval in 1/T between the critical point and 618.15 K. -/
def θ : ℝ := (1 / 618.15 - 1 / 647.1) / (1 / 373.15 - 1 / 647.1)

def Psat : ℝ := 220.64 * Real.exp (-(θ * L))

theorem L_bounds : 5.369 < L ∧ L < 5.396 := by
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  have e : L = 8 * Real.log 2 + Real.log (220.64 / 1.01325 / 256) := by
    unfold L
    rw [show (220.64 / 1.01325 : ℝ) = 2 ^ 8 * (220.64 / 1.01325 / 256) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  have up := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 220.64 / 1.01325 / 256 by norm_num)
  have lo := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 220.64 / 1.01325 / 256 by norm_num)
  have n1 : (220.64 / 1.01325 / 256 : ℝ) - 1 < -0.1493 := by norm_num
  have n2 : (-0.1757 : ℝ) < 1 - (220.64 / 1.01325 / 256 : ℝ)⁻¹ := by norm_num
  rw [e]; constructor <;> linarith

theorem θ_bounds : 0.0637 < θ ∧ θ < 0.0639 := by
  unfold θ; constructor <;> norm_num

theorem y_bounds : 0.342 < θ * L ∧ θ * L < 0.345 := by
  have a := L_bounds
  have b := θ_bounds
  constructor <;> nlinarith [a.1, a.2, b.1, b.2]

theorem Psat_bounds : 153 < Psat ∧ Psat < 159.5 := by
  have h := y_bounds
  have s : Real.exp (-(θ * L)) = Real.exp (-(θ * L / 4)) ^ 4 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have p := Real.exp_pos (-(θ * L / 4))
  have lo : 0.9137 ≤ Real.exp (-(θ * L / 4)) := by
    have := Real.add_one_le_exp (-(θ * L / 4)); linarith [h.2]
  have m1 : Real.exp (θ * L / 4) * Real.exp (-(θ * L / 4)) = 1 := by rw [← Real.exp_add]; simp
  have q := Real.add_one_le_exp (θ * L / 4)
  have hi : Real.exp (-(θ * L / 4)) ≤ 0.9213 := by
    by_contra hc
    push_neg at hc
    have : (1.0855 : ℝ) ≤ Real.exp (θ * L / 4) := by linarith [h.1]
    nlinarith
  have l4 : (0.9137 : ℝ) ^ 4 ≤ Real.exp (-(θ * L / 4)) ^ 4 := pow_le_pow_left₀ (by norm_num) lo 4
  have h4 : Real.exp (-(θ * L / 4)) ^ 4 ≤ (0.9213 : ℝ) ^ 4 := pow_le_pow_left₀ p.le hi 4
  have n1 : (0.6969 : ℝ) < 0.9137 ^ 4 := by norm_num
  have n2 : (0.9213 : ℝ) ^ 4 < 0.7205 := by norm_num
  unfold Psat
  rw [s]
  constructor <;> linarith

axiom P_table : ℝ
axiom P_table_bar : 154 ≤ P_table ∧ P_table ≤ 156

theorem pressurizer_within_error_bar : |Psat - 155| < 5 ∧ |Psat - P_table| < 6 := by
  have h := Psat_bounds
  have m := P_table_bar
  constructor <;> rw [abs_lt] <;> constructor <;> linarith [h.1, h.2, m.1, m.2]

theorem log_slope (a b R : ℝ) (hR : R ≠ 0) (hp : 1 + a * R ≠ 0) :
    HasDerivAt (fun r => -(b * r⁻¹) - Real.log (1 + a * r)) (b / R ^ 2 - a / (1 + a * R)) R := by
  have i := ((hasDerivAt_inv hR).const_mul b).neg
  have l : HasDerivAt (fun r : ℝ => 1 + a * r) a R := by
    simpa using ((hasDerivAt_id R).const_mul a).const_add 1
  refine (i.sub (l.log hp)).congr_deriv ?_
  first | (field_simp; ring) | field_simp

theorem optimum (a b R : ℝ) (hR : 0 < R) (ha : 0 < a) (h : a * R ^ 2 = b * (1 + a * R)) :
    b / R ^ 2 - a / (1 + a * R) = 0 := by
  have hp : 0 < 1 + a * R := by positivity
  rw [sub_eq_zero, div_eq_div_iff (by positivity) hp.ne']; linarith

theorem undermoderated (a b R : ℝ) (hR : 0 < R) (ha : 0 < a) (h : a * R ^ 2 < b * (1 + a * R)) :
    0 < b / R ^ 2 - a / (1 + a * R) := by
  have hp : 0 < 1 + a * R := by positivity
  rw [sub_pos, div_lt_div_iff₀ hp (by positivity)]; exact h

theorem optimum_no_boron : (0.0289 : ℝ) * 5.8 ^ 2 < 0.86 * (1 + 0.0289 * 5.8) ∧
    (0.86 : ℝ) * (1 + 0.0289 * 6.0) < 0.0289 * 6.0 ^ 2 := by constructor <;> norm_num

theorem optimum_1000 : (0.0845 : ℝ) * 3.6 ^ 2 < 0.86 * (1 + 0.0845 * 3.6) ∧
    (0.86 : ℝ) * (1 + 0.0845 * 3.7) < 0.0845 * 3.7 ^ 2 := by constructor <;> norm_num

theorem optimum_2500 : (0.1679 : ℝ) * 2.7 ^ 2 < 0.86 * (1 + 0.1679 * 2.7) ∧
    (0.86 : ℝ) * (1 + 0.1679 * 2.8) < 0.1679 * 2.8 ^ 2 := by constructor <;> norm_num

theorem boron_per_water : (1.27 : ℝ) < 1e-3 * 18 / 10.8 * 767 ∧ (1e-3 * 18 / 10.8 * 767 : ℝ) < 1.28 := by
  constructor <;> norm_num

theorem flow : (15800 : ℝ) < 3.4e9 / ((1422 - 1208) * 1000) ∧ (3.4e9 / ((1422 - 1208) * 1000) : ℝ) < 15900 ∧
    (21 : ℝ) < 3.4e9 / ((1422 - 1208) * 1000) / 740 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

theorem carnot : (0.44 : ℝ) < 1 - 306 / 548 ∧ (1 - 306 / 548 : ℝ) < 0.442 := by constructor <;> norm_num

theorem fuel_per_day : (3.5 : ℝ) < 3.4e9 / 3.204e-11 * 86400 / 6.022e23 * 0.235 ∧
    (3.4e9 / 3.204e-11 * 86400 / 6.022e23 * 0.235 : ℝ) < 3.6 := by constructor <;> norm_num

/-- With t^(−0.2) = 0.194 and (t+T)^(−0.2) = 0.032 as rounded inputs. -/
theorem decay_heat : (0.0106 : ℝ) < 0.066 * (0.194 - 0.032) ∧ (3400 * (0.066 * (0.194 - 0.032)) : ℝ) < 37 := by
  constructor <;> norm_num

end

end WikiPhysics.PressurizedWaterReactor
