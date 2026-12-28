import WikiPhysics.Basic

/-!
# Aeronautics — אווירונאוטיקה

* No experimental axiom: the aircraft data are rounded typical numbers, taken as given.
* `balloon`: lift per cubic metre of air at 373 K in air at 288 K, and 2800 m³. `stall`: v² = 2mg/(ρSC_L).
* `glide_min`: C₀/x + kx ≥ 2 s whenever s² = C₀k (AM–GM). `glide_example`: 1/(2√(C₀k)) between 11.39 and 11.40.
* `human`, `scaling` (2.6⁶ < 315 < 2.61⁶), `breguet_factor`, `sound`, `mach_angle`: worked numbers.
* The logarithm in Breguet's formula was evaluated numerically only.
* `turn`: load factor 1/cos φ and radius v²/(g tan φ). `propulsive`: efficiency 2/(1 + v_e/v). `vacuum_sphere`: the stress in Lana's copper sphere does not depend on its radius.
* `tail`, `fan`: worked numbers with typical, not measured, values.
-/

namespace WikiPhysics.AeronauticsBasics

noncomputable section

theorem balloon : (0.278 : ℝ) < 1.225 * (1 - 288 / 373) ∧ 1.225 * (1 - 288 / 373) < (0.28 : ℝ) ∧
    (780 : ℝ) < 2800 * (1.225 * (1 - 288 / 373)) ∧ 2800 * (1.225 * (1 - 288 / 373)) < (783 : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

theorem stall : (27 : ℝ) ^ 2 < 2 * 1111 * 9.81 / (1.225 * 16.2 * 1.5) ∧
    2 * 1111 * 9.81 / (1.225 * 16.2 * 1.5) < (27.1 : ℝ) ^ 2 := by constructor <;> norm_num

theorem glide_min (C0 k x s : ℝ) (hx : 0 < x) (hs : s ^ 2 = C0 * k) (hk : 0 < k) : 2 * s ≤ C0 / x + k * x := by
  have h1 : C0 / x + k * x - 2 * s = (k * x - s) ^ 2 / (k * x) := by
    have hC : C0 = s ^ 2 / k := by rw [hs, mul_div_assoc, div_self hk.ne', mul_one]
    have hx' := hx.ne'
    have hk' := hk.ne'
    rw [hC]
    field_simp
    ring
  have h2 : 0 ≤ (k * x - s) ^ 2 / (k * x) := by positivity
  linarith

theorem glide_example : 4 * (0.035 * 0.055) * (11.39 : ℝ) ^ 2 < 1 ∧ (1 : ℝ) < 4 * (0.035 * 0.055) * (11.4 : ℝ) ^ 2 := by
  constructor <;> norm_num

theorem best_speed : (37 : ℝ) ^ 2 < 2 * 1111 * 9.81 / (1.225 * 16.2 * 0.798) ∧
    2 * 1111 * 9.81 / (1.225 * 16.2 * 0.798) < (37.2 : ℝ) ^ 2 := by constructor <;> norm_num

theorem human : (261 : ℝ) < 100 * 9.81 / 30 * 8 ∧ 100 * 9.81 / 30 * 8 < (262 : ℝ) := by constructor <;> norm_num

theorem scaling : (2.6 : ℝ) ^ 6 < 350000 / 1111 ∧ (350000 / 1111 : ℝ) < 2.61 ^ 6 := by constructor <;> norm_num

theorem breguet_factor : (1.534e6 : ℝ) < 0.35 * 43e6 / 9.81 ∧ 0.35 * 43e6 / 9.81 < (1.535e6 : ℝ) := by
  constructor <;> norm_num

theorem sound : (295 : ℝ) ^ 2 < 1.4 * 287.05 * 216.65 ∧ 1.4 * 287.05 * 216.65 < (295.1 : ℝ) ^ 2 := by
  constructor <;> norm_num

theorem mach_angle : Real.sin (Real.pi / 6) = 1 / 2 := Real.sin_pi_div_six

theorem turn (Lf m g v r co si : ℝ) (hm : m ≠ 0) (hg : g ≠ 0) (hc : co ≠ 0) (h1 : Lf * co = m * g)
    (h2 : Lf * si = m * v ^ 2 / r) : Lf / (m * g) = 1 / co ∧ v ^ 2 / r = g * (si / co) := by
  have hmg : m * g ≠ 0 := mul_ne_zero hm hg
  constructor
  · rw [div_eq_div_iff hmg hc]; linarith
  · have h3 : m * (v ^ 2 / r) = m * (g * (si / co)) := by
      have e1 : m * (v ^ 2 / r) = m * v ^ 2 / r := by ring
      have e2 : m * (g * (si / co)) = (m * g) * si / co := by ring
      rw [e1, e2, ← h2, ← h1, eq_div_iff hc]; ring
    exact mul_left_cancel₀ hm h3

theorem propulsive (q v ve : ℝ) (hq : q ≠ 0) (hv : 0 < v) (hd : v < ve) :
    q * (ve - v) * v / (1 / 2 * q * (ve ^ 2 - v ^ 2)) = 2 / (1 + ve / v) := by
  have h1 : ve - v ≠ 0 := by linarith
  have h2 : ve + v ≠ 0 := by linarith
  have h3 : v ≠ 0 := hv.ne'
  have e1 : 1 / 2 * q * (ve ^ 2 - v ^ 2) = q * (ve - v) * (1 / 2 * (ve + v)) := by ring
  have e2 : 1 + ve / v = (ve + v) / v := by
    rw [eq_div_iff h3, add_mul, div_mul_cancel₀ _ h3]; ring
  have h4 : q * (ve - v) ≠ 0 := mul_ne_zero hq h1
  have h5 : (1 / 2 * (ve + v)) ≠ 0 := by
    have : 0 < 1 / 2 * (ve + v) := by linarith
    exact this.ne'
  rw [e1, e2, div_div_eq_mul_div, mul_div_mul_left _ _ h4, div_eq_div_iff h5 h2]; ring

theorem fan : |(2 / (1 + 600 / 240) : ℝ) - 0.571| < 0.001 ∧ (2 / (1 + 400 / 240) : ℝ) = 0.75 ∧ (2.25 : ℝ) * (400 - 240) = 600 - 240 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_lt]; constructor <;> norm_num
  · norm_num
  · norm_num

theorem tail : |(10900 * 0.10 / 4.5 : ℝ) - 242| < 1 := by rw [abs_lt]; constructor <;> norm_num

theorem vacuum_sphere (p r ra rm t : ℝ) (hr : r ≠ 0) (ha : ra ≠ 0) (hm : rm ≠ 0) (ht : t = r * ra / (3 * rm)) :
    p * r / (2 * t) = 3 * p * rm / (2 * ra) := by
  rw [ht]
  first | (field_simp; done) | (field_simp; ring)

theorem lana : |(3 * 101325 * 8960 / (2 * 1.225) : ℝ) - 1.11e9| < 0.01e9 := by rw [abs_lt]; constructor <;> norm_num

end

end WikiPhysics.AeronauticsBasics
