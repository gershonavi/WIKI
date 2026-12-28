import WikiPhysics.Basic

/-!
# Thermal conductivity — מוליכות תרמית

**Experimental axioms** (published uncertainties):
* `eta_Ar`: viscosity of dilute argon at 298.15 K, 22.5666(60) µPa·s (standard uncertainty; Berg & Moldover 2012);
* `k_Ar`: thermal conductivity of argon at 300 K, zero density, 0.01761 ± 0.00010 W/(m K) (k = 2; NIST, PMC4872688).

`argon_within_error_bar`: the Chapman–Enskog first-order relation k = (15/4)(R/M)η lies inside the bar of the measured conductivity, with the
viscosity at 298.15 K and also when it is raised by up to 0.48 % for the step to 300 K (this factor, exponent 0.77, is from memory).
`simple_theory_outside_error_bar`: k = c_V η = (3/2)(R/M)η is excluded.

Theory: `kinetic` (difference of the two half-fluxes gives ⅓Cvℓ), `gas_pressure_independent`, `contact_temperature`,
`series_le_parallel` (bounds of layered media), `bridgman`. Arithmetic of the examples: wall, copper (Wiedemann–Franz number), silicon, water,
argon window, hot wire.

**Not checked:** the factor 5/2 itself, the T³ and 1/T laws, the NIST fit for copper, the table values (quoted without bars).
-/

namespace WikiPhysics.ThermalConductivityMain

noncomputable section

axiom eta_Ar : ℝ
/-- Pa s, published standard uncertainty -/
axiom eta_Ar_bar : (pm 22.5666e-6 0.0060e-6).mem eta_Ar
axiom k_Ar : ℝ
/-- W/(m K), published expanded uncertainty (k = 2) -/
axiom k_Ar_bar : (pm 0.01761 0.00010).mem k_Ar

def chapman (eta : ℝ) : ℝ := 15 / 4 * (8.314462618 / 0.039948) * eta

theorem argon_within_error_bar (s : ℝ) (h1 : 1 ≤ s) (h2 : s ≤ 1.0048) : (pm 0.01761 0.00010).mem (chapman (s * eta_Ar)) := by
  obtain ⟨a, b⟩ := eta_Ar_bar
  have a' : (22.56e-6 : ℝ) ≤ eta_Ar := le_trans (by norm_num) a
  have b' : eta_Ar ≤ (22.5727e-6 : ℝ) := le_trans b (by norm_num)
  have l : (22.56e-6 : ℝ) ≤ s * eta_Ar := by nlinarith
  have u : s * eta_Ar ≤ 1.0048 * 22.5727e-6 :=
    mul_le_mul h2 b' (by linarith) (by norm_num)
  unfold chapman
  constructor
  · show (0.01761 : ℝ) - 0.00010 ≤ _
    norm_num at l ⊢; linarith
  · show _ ≤ (0.01761 : ℝ) + 0.00010
    norm_num at u ⊢; linarith

theorem simple_theory_outside_error_bar : 3 / 2 * (8.314462618 / 0.039948) * (1.0048 * eta_Ar) < k_Ar - 0.01 := by
  have b : eta_Ar ≤ (22.5666e-6 : ℝ) + 0.0060e-6 := eta_Ar_bar.2
  have a : (0.01761 : ℝ) - 0.00010 ≤ k_Ar := k_Ar_bar.1
  norm_num at a b ⊢; linarith

/-- fluxes from the hot and the cold side, with energies e0 ± (de/dT)(dT/dx) l -/
theorem kinetic (n v l e0 eT Tx : ℝ) :
    1 / 6 * n * v * ((e0 - eT * Tx * l) - (e0 + eT * Tx * l)) = -(1 / 3 * (n * eT) * v * l) * Tx := by ring

theorem gas_pressure_independent (n s v eT : ℝ) (hn : n ≠ 0) :
    1 / 3 * (n * eT) * v * (1 / (n * s)) = 1 / 3 * eT * v / s := by
  first | (field_simp; done) | (field_simp; ring1)

theorem contact_temperature (e1 e2 T1 T2 T0 : ℝ) (h : 0 < e1 + e2) (hq : e1 * (T1 - T0) = e2 * (T0 - T2)) :
    T0 = (e1 * T1 + e2 * T2) / (e1 + e2) := by
  rw [eq_div_iff h.ne']; linarith

/-- across the layers a stack never conducts better than along them -/
theorem series_le_parallel (f a b : ℝ) (h0 : 0 ≤ f) (h1 : f ≤ 1) (ha : 0 < a) (hb : 0 < b) :
    1 ≤ (f * a + (1 - f) * b) * (f / a + (1 - f) / b) := by
  have key : (f * a + (1 - f) * b) * (f / a + (1 - f) / b) - 1 = f * (1 - f) * (a - b) ^ 2 / (a * b) := by
    field_simp; ring
  have : 0 ≤ f * (1 - f) * (a - b) ^ 2 / (a * b) :=
    div_nonneg (mul_nonneg (mul_nonneg h0 (by linarith)) (sq_nonneg _)) (mul_pos ha hb).le
  linarith

theorem bridgman (kb n23 a cs g : ℝ) (ha : a ≠ 0) : n23 * (3 * kb * a * g) * (cs / a) = 3 * kb * n23 * cs * g := by
  first | (field_simp; done) | (field_simp; ring1)

theorem wall : (0.92 : ℝ) * 10 * (15 / 0.2) = 690 ∧ |10 * 15 / (0.2 / 0.92 + 0.05 / 0.033) - (86.6 : ℝ)| < 0.05 := by
  refine ⟨by norm_num, ?_⟩
  rw [abs_lt]; constructor <;> norm_num

theorem copper_wf : |2.443e-8 * 293 / 1.678e-8 - (426.6 : ℝ)| < 0.05 := by
  rw [abs_lt]; constructor <;> norm_num

theorem silicon_path : |3 * 148 / (1.66e6 * 6400) - (41.8e-9 : ℝ)| < 0.05e-9 := by
  rw [abs_lt]; constructor <;> norm_num

theorem copper_epoxy : (397 + 0.2) / 2 = (198.6 : ℝ) ∧ |1 / (0.5 / 397 + 0.5 / 0.2) - (0.4 : ℝ)| < 0.001 := by
  refine ⟨by norm_num, ?_⟩
  rw [abs_lt]; constructor <;> norm_num

theorem window : (0.026 : ℝ) * (20 / 0.016) = 32.5 ∧ (0.0176 : ℝ) * (20 / 0.016) = 22 := by norm_num

end

end WikiPhysics.ThermalConductivityMain
