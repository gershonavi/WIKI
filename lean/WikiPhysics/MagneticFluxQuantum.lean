import WikiPhysics.Basic

/-!
# Magnetic flux quantum (קוונטום השטף המגנטי)

* Single-valuedness: ∮∇θ·dl = 2πn, and ∇θ = (q/ħ)A deep inside the superconductor,
  so Φ = n · 2πħ/q = n h/q.
* With q = 2e: Φ₀ = h/(2e) ≈ 2.0678338×10⁻¹⁵ Wb; K_J = 1/Φ₀ = 2e/h.
* Experiment: CODATA 2014 (before the 2019 redefinition) K_J = 483 597.8525(30) GHz/V.
  Using a 2σ (95 %) interval, the Cooper-pair value 2e/h is inside the bar and
  London's 1948 single-electron prediction e/h is excluded.
* Abrikosov lattice: n = B/Φ₀ vortices per m², about 4.8×10¹⁴ at 1 T.
* Josephson frequency: 1 µV ↔ about 483.6 MHz.
-/

namespace WikiPhysics.MagneticFluxQuantum

open Real

/-- The algebraic core of the derivation: (ħ/q)·(2πn) = n·h/q with h = 2πħ. -/
theorem flux_from_winding (ħ q : ℝ) (n : ℤ) (hq : q ≠ 0) :
    ħ / q * (2 * π * n) = n * (2 * π * ħ) / q := by
  field_simp; ring

/-- Φ₀ = h/(2e). -/
noncomputable def Φ₀ : ℝ := h / (2 * e)

theorem Φ₀_value : 2.0678338e-15 < Φ₀ ∧ Φ₀ < 2.0678339e-15 := by
  unfold Φ₀ h e; constructor <;> norm_num

/-- Josephson constant of the Cooper-pair theory. -/
noncomputable def KJ_pair : ℝ := 2 * e / h
/-- London's 1948 single-charge value. -/
noncomputable def KJ_London : ℝ := e / h

/-- CODATA 2014: K_J = 483 597.8525(30) GHz/V; bar = ±2σ. -/
axiom KJ_2014 : ℝ
axiom KJ_2014_bar : (pm 483597.8525e9 0.0060e9).mem KJ_2014

theorem pair_within_error_bar : (pm 483597.8525e9 0.0060e9).mem KJ_pair := by
  unfold KJ_pair e h; constructor <;> norm_num

/-- The single-electron flux quantum h/e is excluded: e/h is half of the measured value. -/
theorem london_excluded : ¬ (pm 483597.8525e9 0.0060e9).mem KJ_London := by
  unfold KJ_London e h
  rintro ⟨h1, _⟩
  norm_num at h1

/-- Vortices per square metre at 1 T: B/Φ₀. -/
theorem vortices_1T : 4.8e14 < 1 / Φ₀ ∧ 1 / Φ₀ < 4.9e14 := by
  unfold Φ₀ h e; constructor <;> norm_num

/-- Josephson frequency at 1 µV: K_J × 10⁻⁶ V ≈ 483.6 MHz. -/
theorem josephson_1uV : 483.5e6 < KJ_pair * 1e-6 ∧ KJ_pair * 1e-6 < 483.7e6 := by
  unfold KJ_pair e h; constructor <;> norm_num

/-- Earth's field (50 µT) through 1 cm²: about 2.4 million flux quanta. -/
theorem earth_cm2 : 2.4e6 < 50e-6 * 1e-4 / Φ₀ ∧ 50e-6 * 1e-4 / Φ₀ < 2.5e6 := by
  unfold Φ₀ h e; constructor <;> norm_num

end WikiPhysics.MagneticFluxQuantum
