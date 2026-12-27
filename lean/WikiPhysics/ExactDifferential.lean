import WikiPhysics.Basic

/-!
# Exact differential (דיפרנציאל מדויק)

**Experimental axiom:** the speed of sound in water at 25 °C, `1496.7 ± 1.0 m/s`. The value is a
standard tabulated one, quoted from memory; the bar of 1 m/s is **ours** (published errors
are far smaller) and covers the rounding of the inputs.
* `sound_within_error_bar`: exactness of `dS` and `dF` gives `C_p − C_v = T α²/(ρ κ_T)` per unit
  mass, and with `c² = (C_p/C_v)/(ρ κ_T)` the tabulated `α, κ_T, ρ, C_p` of water give a value in
  the bar;
* `isothermal_outside_error_bar`: the value obtained with `C_v = C_p` lies outside.

Exact checks:
* `exact_diagonal`, `inexact_diagonal`: line integrals of `2xy dx + x² dy` and of `y dx` along the
  diagonal from `(0,0)` to `(1,1)` are `1` and `1/2`;
* `potential_dx`, `potential_dy`: `x² y` has the partial derivatives `2xy` and `x²`;
* `entropy_dT`, `entropy_dV`: `C log T + r log V` has partial derivatives `C/T` and `r/V`;
* `heats`, `entropy_same`: the ideal-gas example, 7199 J against 5470 J, with the same entropy
  change `2.5 R log 2` between 14.40 and 14.42 J/K;
* `cyclic_ideal_gas`, `cyclic_general`: the triple product is `−1`;
* `pressure_coefficient`: `α/κ_T` of water is about 0.568 MPa/K.

Not checked: the general theorem that a closed form on a simply connected domain is exact, the
angle form `dθ`, Carathéodory's theorem, and the figure.
-/

namespace WikiPhysics.ExactDifferential

open WikiPhysics

noncomputable section

theorem exact_diagonal : ∫ t in (0 : ℝ)..1, 3 * t ^ 2 = 1 := by
  rw [intervalIntegral.integral_const_mul, integral_pow]; norm_num

theorem inexact_diagonal : ∫ t in (0 : ℝ)..1, t = 1 / 2 := by
  rw [integral_id]; norm_num

theorem potential_dx (x y : ℝ) : HasDerivAt (fun u : ℝ => u ^ 2 * y) (2 * x * y) x := by
  have h := (hasDerivAt_pow 2 x).mul_const y
  convert h using 1
  norm_num

theorem potential_dy (x y : ℝ) : HasDerivAt (fun v : ℝ => x ^ 2 * v) (x ^ 2) y := by
  have h := (hasDerivAt_id y).const_mul (x ^ 2)
  convert h using 1
  ring

theorem entropy_dT (C r V T : ℝ) (hT : T ≠ 0) :
    HasDerivAt (fun t => C * Real.log t + r * Real.log V) (C / T) T := by
  have h := ((Real.hasDerivAt_log hT).const_mul C).add_const (r * Real.log V)
  convert h using 1

theorem entropy_dV (C r V T : ℝ) (hV : V ≠ 0) :
    HasDerivAt (fun v => C * Real.log T + r * Real.log v) (r / V) V := by
  have h := ((Real.hasDerivAt_log hV).const_mul r).const_add (C * Real.log T)
  convert h using 1

/-- The gas constant, rounded. -/
def Rg : ℝ := 8.314463

def heatA : ℝ := 1.5 * Rg * 300 + Rg * 600 * Real.log 2
def heatB : ℝ := Rg * 300 * Real.log 2 + 1.5 * Rg * 300

theorem heats : (7199 : ℝ) < heatA ∧ heatA < (7200 : ℝ) ∧ (5470 : ℝ) < heatB ∧ heatB < (5471 : ℝ) := by
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  unfold heatA heatB Rg
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

theorem entropy_same : 1.5 * Rg * Real.log 2 + Rg * Real.log 2 = 2.5 * Rg * Real.log 2 ∧
    (14.40 : ℝ) < 2.5 * Rg * Real.log 2 ∧ 2.5 * Rg * Real.log 2 < (14.42 : ℝ) := by
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  unfold Rg
  refine ⟨by ring, ?_, ?_⟩ <;> nlinarith

theorem cyclic_ideal_gas (n r T V P : ℝ) (hn : n ≠ 0) (hr : r ≠ 0) (hV : V ≠ 0) (hP : P ≠ 0)
    (h : P * V = n * r * T) : (-(n * r * T) / V ^ 2) * (n * r / P) * (V / (n * r)) = -1 := by
  rw [← h]
  field_simp

/-- From `dx = a dy + b dz` and `dy = p dx + q dz` for all `dx, dz`: `a p = 1` and `a q = −b`. -/
theorem cyclic_general (a b p q : ℝ) (h : ∀ dx dz : ℝ, dx = a * (p * dx + q * dz) + b * dz) :
    a * p = 1 ∧ a * q = -b := by
  have h1 := h 1 0
  have h2 := h 0 1
  constructor <;> linarith

def alphaW : ℝ := 2.572e-4
def kappaW : ℝ := 4.525e-10
def rhoW : ℝ := 997.05
def cpW : ℝ := 4181.3
def TW : ℝ := 298.15

/-- `C_p − C_v` per kilogram. -/
def diffW : ℝ := TW * alphaW ^ 2 / (rhoW * kappaW)
def soundSq : ℝ := cpW / (cpW - diffW) / (rhoW * kappaW)
def sound : ℝ := Real.sqrt soundSq

theorem diff_value : (43.7 : ℝ) < diffW ∧ diffW < (43.8 : ℝ) := by
  unfold diffW TW alphaW rhoW kappaW; constructor <;> norm_num

theorem pressure_coefficient : (0.568e6 : ℝ) < alphaW / kappaW ∧ alphaW / kappaW < (0.569e6 : ℝ) := by
  unfold alphaW kappaW; constructor <;> norm_num

/-- Measured speed of sound in water, 25 °C (bar ours). -/
axiom cExp : ℝ
axiom cExp_measured : (pm 1496.7 1.0).mem cExp

theorem sound_within_error_bar : (pm 1496.7 1.0).mem sound := by
  constructor
  · show (1496.7 : ℝ) - 1.0 ≤ sound
    unfold sound
    apply Real.le_sqrt_of_sq_le
    unfold soundSq diffW cpW TW alphaW rhoW kappaW
    norm_num
  · show sound ≤ (1496.7 : ℝ) + 1.0
    unfold sound
    rw [Real.sqrt_le_left (by norm_num)]
    unfold soundSq diffW cpW TW alphaW rhoW kappaW
    norm_num

theorem sound_agrees : |sound - cExp| ≤ 2 := by
  obtain ⟨a, b⟩ := sound_within_error_bar
  obtain ⟨c, d⟩ := cExp_measured
  have a' : (1496.7 : ℝ) - 1.0 ≤ sound := a
  have b' : sound ≤ (1496.7 : ℝ) + 1.0 := b
  have c' : (1496.7 : ℝ) - 1.0 ≤ cExp := c
  have d' : cExp ≤ (1496.7 : ℝ) + 1.0 := d
  rw [abs_le]; constructor <;> linarith

theorem isothermal_outside_error_bar : Real.sqrt (1 / (rhoW * kappaW)) < (1496.7 : ℝ) - 1.0 := by
  rw [Real.sqrt_lt' (by norm_num)]
  unfold rhoW kappaW
  norm_num

end

end WikiPhysics.ExactDifferential
