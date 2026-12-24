import WikiPhysics.Basic

/-!
# Temperature drift of electronic parameters

* Axiom (handbook value; the bar is ours): temperature coefficient of resistance of annealed
  copper at 20 °C, α = (3.93 ± 0.02) × 10⁻³ K⁻¹.
* Definitions: absolute drift D_a = P_t − P₀, relative drift D_r = (P_t − P₀)/P₀; coefficients
  per kelvin divide by (t₁ − t₀).
* Propagated: over a 50 K rise a copper winding changes by D_r = α · 50 ∈ [0.1955, 0.1975].
  Propagation only.
* Algebra: (1) in a Wheatstone bridge of four equal-type resistors R(1 + αΔT) the balance ratio
  is independent of ΔT (common-mode drift cancels); (2) for a silicon diode at constant current,
  dV/dT = (V − E_g/q − 3k_BT/q)/T: with V = 0.65 V, E_g = 1.12 eV, T = 300 K this is
  between −1.9 and −1.8 mV/K.
-/

namespace WikiPhysics.TemperatureDrift

def tcrCopper : Bar := ⟨3.93e-3 - 0.02e-3, 3.93e-3 + 0.02e-3⟩

axiom α : ℝ
axiom α_measured : tcrCopper.mem α

theorem copper_50K (a : ℝ) (h : tcrCopper.mem a) : (0.1955 : ℝ) ≤ a * 50 ∧ a * 50 ≤ 0.1975 := by
  obtain ⟨h1, h2⟩ := h
  have h1' : (3.93e-3 - 0.02e-3 : ℝ) ≤ a := h1
  have h2' : a ≤ (3.93e-3 + 0.02e-3 : ℝ) := h2
  constructor <;> linarith

theorem relative_drift_linear (P₀ a dT : ℝ) (h : P₀ ≠ 0) : (P₀ * (1 + a * dT) - P₀) / P₀ = a * dT := by
  field_simp <;> ring

theorem bridge_ratio_cancels (R₁ R₂ a dT : ℝ) (hR : R₂ ≠ 0) (hc : 1 + a * dT ≠ 0) :
    (R₁ * (1 + a * dT)) / (R₂ * (1 + a * dT)) = R₁ / R₂ := by
  rw [mul_div_mul_right _ _ hc]

/-- Diode drift: (0.65 − 1.12 − 3·0.025852)/300 V/K, with 3 k_B T/q = 0.077556 V at 300 K. -/
theorem diode_drift : (-19 / 10000 : ℝ) < (65 / 100 - 112 / 100 - 77556 / 1000000) / 300 ∧
    (65 / 100 - 112 / 100 - 77556 / 1000000 : ℝ) / 300 < -18 / 10000 := by
  constructor <;> norm_num

end WikiPhysics.TemperatureDrift
