import Mathlib

/-!
# Dynamics of a material point

Checked:
* direct problem: x = 3 cos 2t has ẍ = -4x, so F = -8x for m = 2 kg;
* work–energy: d/dt (m v²/2) = m v v̇ (as a derivative statement);
* linear drag: v(t) = v_t (1 - e^{-t/τ}) solves v̇ = (v_t - v)/τ;
* worked numbers: terminal speed 42.8 m/s, curve example (a_n = 6.25, μ ≥ 0.65).
The value artanh(0.9) = 1.472 used for the 6.4 s estimate is not evaluated here.

No experimental axiom: the inputs are illustrative.
-/

namespace WikiPhysics.PointDynamics

noncomputable section

theorem direct_problem (t : ℝ) :
    HasDerivAt (fun t => -6 * Real.sin (2 * t)) (-12 * Real.cos (2 * t)) t ∧
    -12 * Real.cos (2 * t) = -4 * (3 * Real.cos (2 * t)) := by
  constructor
  · have h := ((Real.hasDerivAt_sin (2 * t)).comp t ((hasDerivAt_id t).const_mul 2)).const_mul (-6)
    convert h using 1; simp; ring
  · ring

theorem work_energy (m : ℝ) (v : ℝ → ℝ) (v' t : ℝ) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s => m * v s ^ 2 / 2) (m * v t * v') t := by
  have h := ((hv.pow 2).const_mul m).div_const 2
  convert h using 1; simp; ring

theorem linear_drag (vt τ t : ℝ) (hτ : τ ≠ 0) :
    HasDerivAt (fun s => vt * (1 - Real.exp (-s / τ))) ((vt - vt * (1 - Real.exp (-t / τ))) / τ) t := by
  have h1 : HasDerivAt (fun s : ℝ => -s / τ) (-1 / τ) t := by
    simpa using ((hasDerivAt_id t).neg).div_const τ
  have h2 := ((h1.exp).const_sub 1).const_mul vt
  convert h2 using 1
  first | (field_simp; ring) | ring | (field_simp)

theorem terminal_speed : 42.7 < Real.sqrt (2 * 80 * 9.81 / (1.225 * 1.0 * 0.7)) ∧
    Real.sqrt (2 * 80 * 9.81 / (1.225 * 1.0 * 0.7)) < 42.9 := by
  constructor
  · rw [show (42.7 : ℝ) = Real.sqrt (42.7 ^ 2) by rw [Real.sqrt_sq]; norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [show (42.9 : ℝ) = Real.sqrt (42.9 ^ 2) by rw [Real.sqrt_sq]; norm_num]
    exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)

theorem curve : (25 : ℝ) ^ 2 / 100 = 6.25 ∧
    0.65 < Real.sqrt (6.25 ^ 2 + 1.5 ^ 2) / 9.81 ∧ Real.sqrt (6.25 ^ 2 + 1.5 ^ 2) / 9.81 < 0.66 := by
  refine ⟨by norm_num, ?_, ?_⟩
  · rw [lt_div_iff₀ (by norm_num)]
    rw [show (0.65 : ℝ) * 9.81 = Real.sqrt ((0.65 * 9.81) ^ 2) by rw [Real.sqrt_sq]; norm_num]
    exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  · rw [div_lt_iff₀ (by norm_num)]
    rw [show (0.66 : ℝ) * 9.81 = Real.sqrt ((0.66 * 9.81) ^ 2) by rw [Real.sqrt_sq]; norm_num]
    exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)

end

end WikiPhysics.PointDynamics
