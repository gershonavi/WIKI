import WikiPhysics.Basic

/-!
# Landauer's principle (עקרון לנדאואר)

**Experimental axioms** (Jun, Gavrilov and Bechhoefer, Phys. Rev. Lett. 113, 190601, 2014), in units of `kT`, extrapolated
to infinitely slow cycles, with the published one-sigma errors:
* `wErase = 0.71 ± 0.03` for erasing one bit; `wControl = 0.05 ± 0.03` for the same motions without erasure.
* `landauer_within_error_bar`: `ln 2` lies inside the first bar;
* `erasure_not_free`: zero work is excluded for erasure;
* `control_near_zero`: zero is just outside the one-sigma bar of the control run, and inside twice that bar.

Derivations: `compression_work` (the work `kT ln(V₁/V₂)` as a primitive), `halving` (halving the volume costs `kT ln 2`),
`second_law_bound`. Numbers: `2.87 × 10⁻²¹ J` at 300 K, the transistor example, the AND gate (`¾ ln 3` form),
and the factor for a drag at finite speed.

Not checked: the finite-time fit coefficients, the 2012, 2016 and 2018 experiments, and the figure.
-/

namespace WikiPhysics.LandauerPrinciple

open WikiPhysics

noncomputable section

axiom wErase : ℝ
axiom wControl : ℝ
axiom wErase_measured : (pm 0.71 0.03).mem wErase
axiom wControl_measured : (pm 0.05 0.03).mem wControl

theorem landauer_within_error_bar : (pm 0.71 0.03).mem (Real.log 2) := by
  have a := Real.log_two_gt_d9
  have b := Real.log_two_lt_d9
  constructor
  · show (0.71 : ℝ) - 0.03 ≤ Real.log 2
    linarith
  · show Real.log 2 ≤ (0.71 : ℝ) + 0.03
    linarith

theorem erasure_not_free : 0 < wErase := by
  have h : (0.71 : ℝ) - 0.03 ≤ wErase := wErase_measured.1
  linarith

theorem control_near_zero : 0 < wControl ∧ (pm 0.05 0.06).mem (0 : ℝ) := by
  have h : (0.05 : ℝ) - 0.03 ≤ wControl := wControl_measured.1
  refine ⟨by linarith, ?_, ?_⟩
  · show (0.05 : ℝ) - 0.06 ≤ 0
    norm_num
  · show (0 : ℝ) ≤ 0.05 + 0.06
    norm_num

/-- `kT/V` is the derivative of `kT ln V` -/
theorem compression_work (kT V : ℝ) (hV : 0 < V) :
    HasDerivAt (fun V : ℝ => kT * Real.log V) (kT / V) V := by
  have h := (Real.hasDerivAt_log hV.ne').const_mul kT
  convert h using 1

theorem halving (kT V : ℝ) (hV : 0 < V) : kT * Real.log V - kT * Real.log (V / 2) = kT * Real.log 2 := by
  rw [Real.log_div hV.ne' two_ne_zero]; ring

/-- total entropy cannot fall: `Q/T − k ln 2 ≥ 0` gives `Q ≥ kT ln 2` -/
theorem second_law_bound (Q T k : ℝ) (hT : 0 < T) (h : 0 ≤ Q / T - k * Real.log 2) : k * T * Real.log 2 ≤ Q := by
  have h1 : k * Real.log 2 ≤ Q / T := by linarith
  rw [le_div_iff₀ hT] at h1
  linarith

/-- unit `10⁻²¹ J`, 300 K -/
theorem room_temperature : (2.870 : ℝ) < WikiPhysics.kB * 300 * Real.log 2 / 1e-21 ∧
    WikiPhysics.kB * 300 * Real.log 2 / 1e-21 < (2.872 : ℝ) := by
  have a := Real.log_two_gt_d9
  have b := Real.log_two_lt_d9
  unfold WikiPhysics.kB
  constructor <;> norm_num <;> linarith

theorem transistor : (8500 : ℝ) < 0.5 * 0.1e-15 * 0.7 ^ 2 / 2.871e-21 ∧
    0.5 * 0.1e-15 * 0.7 ^ 2 / 2.871e-21 < (8600 : ℝ) := by
  constructor <;> norm_num

/-- AND gate: output entropy in nats is `2 ln 2 − ¾ ln 3`, so the loss is `¾ ln 3`; here with `ln 3 = 1.0986` -/
theorem and_gate (L2 L3 : ℝ) : 2 * L2 - (3 / 4 * (2 * L2 - L3) + 1 / 4 * (2 * L2)) = 3 / 4 * L3 := by ring

theorem and_gate_value : (0.823 : ℝ) < 3 / 4 * 1.0986 ∧ 3 / 4 * 1.0986 < (0.825 : ℝ) := by
  constructor <;> norm_num

/-- dragging with friction `γ` over `L` in time `τ`: with `D = kT/γ` the work is `kT (L²/D)/τ` -/
theorem drag_work (γ L τ kT : ℝ) (hτ : τ ≠ 0) (hk : kT ≠ 0) (hγ : γ ≠ 0) :
    γ * (L / τ) * L = kT * (L ^ 2 / (kT / γ)) / τ := by
  field_simp

/-- one cycle of ten time units -/
theorem fit_example : (0.71 : ℝ) + 1.39 / 10 = 0.849 := by norm_num

end

end WikiPhysics.LandauerPrinciple
