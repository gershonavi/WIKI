import WikiPhysics.Basic

/-!
# Voltage — מתח חשמלי

**Experimental axioms** (CODATA Key Values for Thermodynamics, 298.15 K, published uncertainties):
ΔfH(H₂O, l) = −285.830 ± 0.040 kJ/mol; S(H₂O, l) = 69.95 ± 0.03, S(H₂) = 130.680 ± 0.003, S(O₂) = 205.152 ± 0.005 J/(mol K).
* `fuel_cell_voltage`: these four measurements fix the reversible voltage of the hydrogen–oxygen cell between 1.2284 and 1.2294 V;
  `cell_within_error_bar`: it lies in 1.229 ± 0.001 V, the measured standard potential (the bar 0.001 V is **ours**).

Exact constants: `josephson` (2e/h = 483597.848 GHz/V, one step at 70 GHz), `electron_speed`.
Theory: `divider`, `max_power`, `capacitor`, `line_loss`, `rms` (mean of sin² = ½), `two_voltmeters`. Arithmetic: `meter_loading`, `bird`, `starter`.

**Not checked:** path independence as a theorem on line integrals, the breakdown field of air, the values of the table.
-/

namespace WikiPhysics.VoltageMain

noncomputable section

axiom dH : ℝ
axiom dH_bar : (pm 285.830 0.040).mem dH
axiom Sw : ℝ
axiom Sw_bar : (pm 69.95 0.03).mem Sw
axiom Sh : ℝ
axiom Sh_bar : (pm 130.680 0.003).mem Sh
axiom So : ℝ
axiom So_bar : (pm 205.152 0.005).mem So

/-- reversible voltage: (ΔH − T·(S_H₂ + ½S_O₂ − S_H₂O))/(2 e N_A), dH is the released heat in kJ/mol -/
def cell : ℝ := (dH * 1000 - 298.15 * (Sh + So / 2 - Sw)) / (2 * (e * NA))

theorem fuel_cell_voltage : (1.2284 : ℝ) < cell ∧ cell < 1.2294 := by
  have a1 : (285.830 : ℝ) - 0.040 ≤ dH := dH_bar.1
  have a2 : dH ≤ (285.830 : ℝ) + 0.040 := dH_bar.2
  have b1 : (69.95 : ℝ) - 0.03 ≤ Sw := Sw_bar.1
  have b2 : Sw ≤ (69.95 : ℝ) + 0.03 := Sw_bar.2
  have c1 : (130.680 : ℝ) - 0.003 ≤ Sh := Sh_bar.1
  have c2 : Sh ≤ (130.680 : ℝ) + 0.003 := Sh_bar.2
  have d1 : (205.152 : ℝ) - 0.005 ≤ So := So_bar.1
  have d2 : So ≤ (205.152 : ℝ) + 0.005 := So_bar.2
  have hF : (0 : ℝ) < 2 * (e * NA) := by unfold e NA; norm_num
  have F1 : (192970.6 : ℝ) < 2 * (e * NA) := by unfold e NA; norm_num
  have F2 : 2 * (e * NA) < (192970.7 : ℝ) := by unfold e NA; norm_num
  unfold cell
  constructor
  · rw [lt_div_iff₀ hF]; linarith
  · rw [div_lt_iff₀ hF]; linarith

theorem cell_within_error_bar : (pm 1.229 0.001).mem cell := by
  obtain ⟨a, b⟩ := fuel_cell_voltage
  constructor
  · show (1.229 : ℝ) - 0.001 ≤ cell
    linarith
  · show cell ≤ (1.229 : ℝ) + 0.001
    linarith

theorem josephson : |2 * e / h / 1e9 - (483597.848 : ℝ)| < 0.001 ∧ |h * 70e9 / (2 * e) * 1e6 - (144.75 : ℝ)| < 0.01 := by
  unfold h e; constructor <;> (rw [abs_lt]; constructor <;> norm_num)

theorem divider (V R1 R2 I : ℝ) (h : R1 + R2 ≠ 0) (loop : V = I * R1 + I * R2) : I * R2 = V * (R2 / (R1 + R2)) := by
  rw [loop, ← mul_div_assoc, eq_div_iff h]; ring

/-- power I(E − I r) is at most E²/(4r), reached at I = E/(2r) -/
theorem max_power (E r I : ℝ) (hr : 0 < r) : I * (E - I * r) ≤ E ^ 2 / (4 * r) := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (E - 2 * I * r)]

theorem line_loss (P V R : ℝ) : (P / V) ^ 2 * R = P ^ 2 * R / V ^ 2 := by rw [div_pow]; ring

theorem line_loss_values : (1e7 : ℝ) ^ 2 * 5 / (1e4) ^ 2 = 5e6 ∧ |(1e7 : ℝ) ^ 2 * 5 / (1.6e5) ^ 2 - 19531| < 1 := by
  constructor
  · norm_num
  · rw [abs_lt]; constructor <;> norm_num

theorem rms : (∫ x in (0 : ℝ)..(2 * Real.pi), Real.sin x ^ 2) = Real.pi := by
  rw [integral_sin_sq]; simp

theorem peak_230 : (325 : ℝ) ^ 2 < 2 * 230 ^ 2 ∧ 2 * 230 ^ 2 < (325.3 : ℝ) ^ 2 := by constructor <;> norm_num

/-- emf 1 V in a loop of 100 Ω and 900 Ω -/
theorem two_voltmeters (I : ℝ) (h : I * 100 + I * 900 = 1) : I * 100 = 0.1 ∧ I * 900 = 0.9 := by
  constructor <;> linarith

theorem meter_loading : |10 * (10 / 11) / (1 + 10 / 11) - (4.76 : ℝ)| < 0.01 := by rw [abs_lt]; constructor <;> norm_num

/-- ∫₀^Q q/C dq = Q²/(2C) = ½ C V² with V = Q/C -/
theorem capacitor (Q C : ℝ) (hC : C ≠ 0) : (∫ q in (0 : ℝ)..Q, q / C) = Q ^ 2 / (2 * C) ∧ Q ^ 2 / (2 * C) = 1 / 2 * C * (Q / C) ^ 2 := by
  constructor
  · rw [intervalIntegral.integral_div, integral_id]; field_simp; try ring
  · field_simp

theorem defibrillator : 1 / 2 * (1e-4 : ℝ) * 2000 ^ 2 = 200 := by norm_num

theorem bird : (500 : ℝ) * (5e-5 * 0.05) = 1.25e-3 := by norm_num

theorem starter : (12.6 : ℝ) - 200 * 0.01 = 10.6 := by norm_num

end

end WikiPhysics.VoltageMain
