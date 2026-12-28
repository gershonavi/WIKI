import WikiPhysics.Basic

/-!
# Lewis number (מספר לואיס)

Exact statements:
* `sc_over_pr`: `Le = Sc/Pr`; `wet_bulb`: the heat balance gives `ρw - ρv = h (T - Tw)/(hm Λ)`;
* `flame_ball`: `k ΔT/R = ρ D q Y/R` gives `ΔT = (q Y/cp)/Le`;
* `le_two_thirds`: with x³ = Le = 0.87 (x = Le^{1/3}) the factor x² lies between 0.91 and 0.912.

Experiment (axiom):
* `A_meas`: psychrometer coefficient of ventilated instruments, 6.50 to 6.78 e-4 per K (WMO Guide No. 8, 2018, a range of
  published values, not a statistical error).
* `lewis_relation_outside_error_bar`: the simple theory with Le = 0.87 gives 6.0e-4, below the range, by less than 13 %
  (heat by radiation and conduction is left out of the theory).
* `accidental_unit_lewis`: Le = 1 would give 6.6e-4, inside the range, by coincidence.

Diffusivities, heats and the flame data are typical handbook values, from memory.
-/

namespace WikiPhysics.LewisNumber

noncomputable section

theorem sc_over_pr (nu a D : ℝ) (hn : nu ≠ 0) (ha : a ≠ 0) (hD : D ≠ 0) :
    a / D = (nu / D) / (nu / a) := by
  field_simp

theorem wet_bulb (h hm L dT dr : ℝ) (h1 : hm * L ≠ 0) (bal : h * dT = hm * dr * L) :
    dr = h / (hm * L) * dT := by
  rw [div_mul_eq_mul_div, eq_div_iff h1]
  linarith

theorem flame_ball (k rho cp D q Y R dT : ℝ) (hk : k ≠ 0) (hr : rho ≠ 0) (hc : cp ≠ 0) (hD : D ≠ 0) (hR : R ≠ 0)
    (bal : k * dT / R = rho * D * q * Y / R) : dT = (q * Y / cp) / ((k / (rho * cp)) / D) := by
  have h1 : k * dT = rho * D * q * Y := by
    have := congrArg (fun z => z * R) bal
    simpa [div_mul_cancel₀, hR] using this
  have h2 : dT = rho * D * q * Y / k := by
    rw [eq_div_iff hk]; linarith
  rw [h2]
  field_simp

/-- `x = Le^{1/3}` for Le = 0.87 -/
theorem le_two_thirds (x : ℝ) (hx : 0 < x) (h : x ^ 3 = 0.87) : (0.911 : ℝ) < x ^ 2 ∧ x ^ 2 < (0.912 : ℝ) := by
  have h1 : (0.9545 : ℝ) < x := by
    by_contra hc
    have : x ≤ 0.9545 := not_lt.mp hc
    have h2 : x ^ 3 ≤ 0.9545 ^ 3 := by gcongr
    norm_num at h2
    linarith
  have h2 : x < (0.9548 : ℝ) := by
    by_contra hc
    have : (0.9548 : ℝ) ≤ x := not_lt.mp hc
    have h3 : (0.9548 : ℝ) ^ 3 ≤ x ^ 3 := by gcongr
    norm_num at h3
    linarith
  constructor <;> nlinarith

/-! ## Psychrometer coefficient -/

axiom A_meas : ℝ
axiom A_meas_bar : (6.50e-4 : ℝ) ≤ A_meas ∧ A_meas ≤ 6.78e-4

/-- `A = cp Le^{2/3} / (0.622 Λ)`, with `y = Le^{2/3}` -/
def A_th (y : ℝ) : ℝ := 1006 * y / (0.622 * 2.45e6)

theorem lewis_relation_outside_error_bar (y : ℝ) (h1 : (0.911 : ℝ) < y) (h2 : y < (0.912 : ℝ)) :
    (6.0e-4 : ℝ) < A_th y ∧ A_th y < A_meas ∧ A_meas < 1.13 * A_th y := by
  have a1 := A_meas_bar.1
  have a2 := A_meas_bar.2
  have e : A_th y = y * (1006 / (0.622 * 2.45e6)) := by unfold A_th; ring
  have c1 : (6.601e-4 : ℝ) < 1006 / (0.622 * 2.45e6) := by norm_num
  have c2 : (1006 / (0.622 * 2.45e6) : ℝ) < 6.602e-4 := by norm_num
  have b1 : (6.01e-4 : ℝ) < A_th y := by rw [e]; nlinarith
  have b2 : A_th y < (6.03e-4 : ℝ) := by rw [e]; nlinarith
  refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem accidental_unit_lewis : (6.50e-4 : ℝ) ≤ A_th 1 ∧ A_th 1 ≤ 6.78e-4 := by
  unfold A_th
  constructor <;> norm_num

/-! ## Worked numbers -/

theorem humidity : (17.3 : ℝ) < 23.4 - 6.0e-4 * 1013 * 10 ∧ (23.4 - 6.0e-4 * 1013 * 10 : ℝ) < (17.4 : ℝ) := by norm_num

theorem hydrogen : (328 : ℝ) < 0.04 * 242000 / 29.5 ∧ (0.04 * 242000 / 29.5 : ℝ) < (329 : ℝ) ∧
    (1090 : ℝ) < 328 / 0.3 := by norm_num

theorem gills : (800 : ℝ) < 4186 * 22 / 110 := by norm_num

end

end WikiPhysics.LewisNumber
