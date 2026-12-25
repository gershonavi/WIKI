import Mathlib

/-!
# Child–Langmuir three-halves law

`J = (4 ε0 / 9) √(2e/m) V^{3/2} / d²` for a planar vacuum diode.

No experimental axiom: this file checks the numerical coefficient for electrons,
the worked example, the scaling `V → 4V ⇒ J → 8J`, the transit time `τ = 3d/v_f`
for the space-charge-limited trajectory `x = d (t/τ)^3`, and the first integral of
the Mott–Gurney field `E(x) = √(2 J x / (ε μ))`.
Constants: `e` (exact SI), `ε0`, `m_e` (CODATA 2018 values, used as plain defs).
-/

namespace WikiPhysics.ThreeHalvesLaw

open Real

def qe : ℝ := 1.602176634e-19
def eps0 : ℝ := 8.8541878128e-12
def me : ℝ := 9.1093837015e-31

/-- Child coefficient (perveance per unit area × d²) for electrons. -/
noncomputable def childCoef : ℝ := 4 * eps0 / 9 * Real.sqrt (2 * qe / me)

theorem sqrt_bounds : (593096 : ℝ) < Real.sqrt (2 * qe / me) ∧
    Real.sqrt (2 * qe / me) < 593097 := by
  unfold qe me
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem childCoef_bounds : (2.3339e-6 : ℝ) < childCoef ∧ childCoef < 2.3340e-6 := by
  obtain ⟨h1, h2⟩ := sqrt_bounds
  unfold childCoef eps0
  constructor <;> nlinarith

/-- Worked example: V = 100 V, d = 1 mm ⇒ J ∈ (2333, 2334) A/m². -/
theorem example_current :
    (2333 : ℝ) < childCoef * 1000 / (1e-3) ^ 2 ∧ childCoef * 1000 / (1e-3) ^ 2 < 2334 := by
  obtain ⟨h1, h2⟩ := childCoef_bounds
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith

theorem four_rpow : (4:ℝ) ^ ((3:ℝ)/2) = 8 := by
  rw [show (4:ℝ) = 2 ^ (2:ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
  norm_num

/-- Quadrupling the voltage multiplies the space-charge-limited current by 8. -/
theorem scaling (P V : ℝ) (hV : 0 ≤ V) :
    P * (4 * V) ^ ((3:ℝ)/2) = 8 * (P * V ^ ((3:ℝ)/2)) := by
  rw [Real.mul_rpow (by norm_num) hV, four_rpow]
  ring

/-- Space-charge-limited trajectory `x(t) = d (t/τ)^3`: arrival speed is `3d/τ`,
so the transit time is `τ = 3d / v_f` (vs `2d / v_f` without space charge). -/
theorem trajectory_speed (d τ : ℝ) (hτ : τ ≠ 0) :
    HasDerivAt (fun t => d * (t / τ) ^ 3) (3 * d / τ) τ := by
  have h := ((hasDerivAt_id τ).div_const τ).pow 3
  have h2 := h.const_mul d
  convert h2 using 1
  simp
  field_simp
  try ring

/-- Mott–Gurney: `E(x) = √(k x)` with `k = 2J/(εμ)` satisfies `E E' = k/2 = J/(εμ)`. -/
theorem mott_gurney_first_integral (k x : ℝ) (hk : 0 < k) (hx : 0 < x) :
    HasDerivAt (fun y => Real.sqrt (k * y)) (k / (2 * Real.sqrt (k * x))) x ∧
    Real.sqrt (k * x) * (k / (2 * Real.sqrt (k * x))) = k / 2 := by
  have hpos : 0 < k * x := mul_pos hk hx
  constructor
  · have h1 : HasDerivAt (fun y => k * y) k x := by
      simpa using (hasDerivAt_id x).const_mul k
    have h2 := h1.sqrt hpos.ne'
    convert h2 using 1
  · have hs : 0 < Real.sqrt (k * x) := Real.sqrt_pos.mpr hpos
    field_simp

/-- Ion vs electron current: `√(m_p/m_e) ∈ (42.85, 42.86)` with m_p = 1.67262192369e-27 kg. -/
theorem proton_ratio : (42.85:ℝ) < Real.sqrt (1.67262192369e-27 / me) ∧
    Real.sqrt (1.67262192369e-27 / me) < 42.86 := by
  unfold me
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

end WikiPhysics.ThreeHalvesLaw
