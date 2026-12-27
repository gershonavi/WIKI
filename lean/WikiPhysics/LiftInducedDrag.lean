import Mathlib

/-!
# Lift-induced drag — גרר מושרה

Checks of the derivations and worked numbers in the article.

* `momentum_drag`: with downwash w = 2L/(ρVπb²) and D_i = L·w/V, D_i = L²/(qπb²), q = ρV²/2.
* `elliptic_downwash`: for elliptic loading, L = ρVΓ₀πb/4 and w = Γ₀/(2b) give w = 2L/(πρVb²).
* `coefficient_form`: with C_L = L/(qS) and AR = b²/S, D_i/(qS) = C_L²/(π AR).
* `min_drag_equal`: at q*² = W²/(πeb²SC_D0) the parasitic drag q*SC_D0 equals the induced drag
  W²/(q*πeb²).
* `min_power_ratio`: if aV⁴ = c/3 (dP/dV = 0 for P = aV³ + c/V) then the parasitic power aV³ is one third
  of the induced power c/V; `fourth_root_three`: 0.7598 < 3^{−1/4} < 0.7599.
* `light_aircraft`: for W = 10 kN, b = 11 m, S = 16.2 m², e = 0.8, C_D0 = 0.03: the minimum-drag
  dynamic pressure W/(b√(πeSC_D0)) is between 822 and 823 Pa; (L/D)_max = ½√(πe·AR/C_D0) is between
  12.50 and 12.52; at 60 m/s the induced drag is 149.1–149.2 N and the parasitic drag 1071.63 N.
* `glider`: ½√(π·0.9·25/0.012) is between 38.3 and 38.5.
* `ground_effect`: (16h/b)²/(1+(16h/b)²) is 64/164 at h/b = 0.05 and 256/356 at h/b = 0.1.
* `wake_vortex`: Γ₀ = 4W/(πρVb) for W = 4·10⁶ N, V = 70 m/s, b = 80 m is between 742 and 743 m²/s, and
  the pair (spacing πb/4) descends at 2Γ₀/(π²b), between 1.88 and 1.89 m/s.

No experimental axiom: the aircraft data are illustrative; the ground-effect factor is an empirical
fit used as given.
-/

namespace WikiPhysics.LiftInducedDrag

noncomputable section

open Real

theorem momentum_drag (L ρ V b : ℝ) (hρ : ρ ≠ 0) (hV : V ≠ 0) (hb : b ≠ 0) :
    L * (2 * L / (ρ * V * π * b ^ 2)) / V = L ^ 2 / ((1 / 2 * ρ * V ^ 2) * π * b ^ 2) := by
  have hpi : π ≠ 0 := Real.pi_ne_zero
  first | (field_simp; ring) | field_simp

theorem elliptic_downwash (ρ V Γ b : ℝ) (hρ : ρ ≠ 0) (hV : V ≠ 0) (hb : b ≠ 0) :
    Γ / (2 * b) = 2 * (ρ * V * Γ * π * b / 4) / (π * ρ * V * b ^ 2) := by
  have hpi : π ≠ 0 := Real.pi_ne_zero
  first | (field_simp; ring) | field_simp

theorem coefficient_form (L q S b : ℝ) (hq : q ≠ 0) (hS : S ≠ 0) (hb : b ≠ 0) :
    L ^ 2 / (q * π * b ^ 2) / (q * S) = (L / (q * S)) ^ 2 / (π * (b ^ 2 / S)) := by
  have hpi : π ≠ 0 := Real.pi_ne_zero
  first | (field_simp; ring) | field_simp

theorem min_drag_equal (q W S C e b : ℝ) (hq : q ≠ 0) (he : e ≠ 0) (hb : b ≠ 0) (hS : S ≠ 0)
    (hC : C ≠ 0) (h : q ^ 2 = W ^ 2 / (π * e * b ^ 2 * S * C)) :
    q * S * C = W ^ 2 / (q * π * e * b ^ 2) := by
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have hden : π * e * b ^ 2 * S * C ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hpi he) (pow_ne_zero 2 hb)) hS) hC
  have hq2 : q * π * e * b ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hq hpi) he) (pow_ne_zero 2 hb)
  rw [eq_div_iff hq2]
  have h2 : q ^ 2 * (π * e * b ^ 2 * S * C) = W ^ 2 := by
    rw [h]; exact div_mul_cancel₀ _ hden
  linear_combination h2

theorem min_power_ratio (a c V : ℝ) (hV : V ≠ 0) (h : a * V ^ 4 = c / 3) :
    a * V ^ 3 = (c / V) / 3 := by
  have : a * V ^ 3 = a * V ^ 4 / V := by rw [eq_div_iff hV]; ring
  rw [this, h]; ring

theorem fourth_root_three : (0.7598 : ℝ) ^ 4 * 3 < 1 ∧ (1 : ℝ) < 0.7599 ^ 4 * 3 := by
  constructor <;> norm_num

theorem light_aircraft :
    (822 : ℝ) < 1e4 / (11 * Real.sqrt (π * 0.8 * 16.2 * 0.03)) ∧
      1e4 / (11 * Real.sqrt (π * 0.8 * 16.2 * 0.03)) < 823 ∧
      (12.50 : ℝ) < 1 / 2 * Real.sqrt (π * 0.8 * (11 ^ 2 / 16.2) / 0.03) ∧
      1 / 2 * Real.sqrt (π * 0.8 * (11 ^ 2 / 16.2) / 0.03) < 12.52 ∧
      (149.1 : ℝ) < (1e4) ^ 2 / ((1 / 2 * 1.225 * 60 ^ 2) * π * 0.8 * 11 ^ 2) ∧
      (1e4 : ℝ) ^ 2 / ((1 / 2 * 1.225 * 60 ^ 2) * π * 0.8 * 11 ^ 2) < 149.2 ∧
      (1 / 2 * 1.225 * 60 ^ 2) * 16.2 * 0.03 = (1071.63 : ℝ) := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have s1 : (1.1051 : ℝ) < Real.sqrt (π * 0.8 * 16.2 * 0.03) := by
    rw [Real.lt_sqrt (by norm_num)]; nlinarith
  have s2 : Real.sqrt (π * 0.8 * 16.2 * 0.03) < 1.1053 := by
    rw [Real.sqrt_lt' (by norm_num)]; nlinarith
  have hx : π * 0.8 * (11 ^ 2 / 16.2) / 0.03 = π * (48400 / 243) := by ring
  have t1 : (25.00 : ℝ) < Real.sqrt (π * 0.8 * (11 ^ 2 / 16.2) / 0.03) := by
    rw [hx, Real.lt_sqrt (by norm_num)]; nlinarith
  have t2 : Real.sqrt (π * 0.8 * (11 ^ 2 / 16.2) / 0.03) < 25.04 := by
    rw [hx, Real.sqrt_lt' (by norm_num)]; nlinarith
  have hs : (0 : ℝ) < 11 * Real.sqrt (π * 0.8 * 16.2 * 0.03) := by positivity
  have hd : (0 : ℝ) < (1 / 2 * 1.225 * 60 ^ 2) * π * 0.8 * 11 ^ 2 := by positivity
  refine ⟨?_, ?_, by linarith, by linarith, ?_, ?_, by norm_num⟩
  · rw [lt_div_iff₀ hs]; nlinarith
  · rw [div_lt_iff₀ hs]; nlinarith
  · rw [lt_div_iff₀ hd]; nlinarith
  · rw [div_lt_iff₀ hd]; nlinarith

theorem glider :
    (38.3 : ℝ) < 1 / 2 * Real.sqrt (π * 0.9 * 25 / 0.012) ∧
      1 / 2 * Real.sqrt (π * 0.9 * 25 / 0.012) < 38.5 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hx : π * 0.9 * 25 / 0.012 = π * 1875 := by ring
  have t1 : (76.6 : ℝ) < Real.sqrt (π * 0.9 * 25 / 0.012) := by
    rw [hx, Real.lt_sqrt (by norm_num)]; nlinarith
  have t2 : Real.sqrt (π * 0.9 * 25 / 0.012) < 77 := by
    rw [hx, Real.sqrt_lt' (by norm_num)]; nlinarith
  constructor <;> linarith

theorem ground_effect :
    (16 * (0.05 : ℝ)) ^ 2 / (1 + (16 * 0.05) ^ 2) = 64 / 164 ∧
      (16 * (0.1 : ℝ)) ^ 2 / (1 + (16 * 0.1) ^ 2) = 256 / 356 := by
  constructor <;> norm_num

theorem wake_vortex :
    (742 : ℝ) < 4 * 4e6 / (π * 1.225 * 70 * 80) ∧ 4 * 4e6 / (π * 1.225 * 70 * 80) < 743 ∧
      (1.88 : ℝ) < 2 * (4 * 4e6 / (π * 1.225 * 70 * 80)) / (π ^ 2 * 80) ∧
      2 * (4 * 4e6 / (π * 1.225 * 70 * 80)) / (π ^ 2 * 80) < 1.89 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hp : (0 : ℝ) < π := Real.pi_pos
  have hd : (0 : ℝ) < π * 1.225 * 70 * 80 := by positivity
  have e1 : 2 * (4 * 4e6 / (π * 1.225 * 70 * 80)) / (π ^ 2 * 80) = 32e6 / (π ^ 3 * 1.225 * 70 * 80 * 80) := by
    first | (field_simp; ring) | field_simp | ring
  have hsq1 : (3.1415 : ℝ) ^ 2 < π ^ 2 := by nlinarith
  have hsq2 : π ^ 2 < (3.1416 : ℝ) ^ 2 := by nlinarith
  have m1 := mul_lt_mul'' hsq1 p1 (by norm_num) (by norm_num)
  have m2 := mul_lt_mul'' hsq2 p2 (by positivity) (by positivity)
  have c1 : (31.003 : ℝ) < π ^ 3 := by
    have : π ^ 3 = π ^ 2 * π := by ring
    rw [this]; linarith [show (31.003 : ℝ) < 3.1415 ^ 2 * 3.1415 by norm_num]
  have c2 : π ^ 3 < (31.007 : ℝ) := by
    have : π ^ 3 = π ^ 2 * π := by ring
    rw [this]; linarith [show (3.1416 : ℝ) ^ 2 * 3.1416 < 31.007 by norm_num]
  have hd3 : (0 : ℝ) < π ^ 3 * 1.225 * 70 * 80 * 80 := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ hd]; nlinarith
  · rw [div_lt_iff₀ hd]; nlinarith
  · rw [e1, lt_div_iff₀ hd3]; nlinarith
  · rw [e1, div_lt_iff₀ hd3]; nlinarith

end

end WikiPhysics.LiftInducedDrag
