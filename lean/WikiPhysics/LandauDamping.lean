import Mathlib

/-!
# Landau damping (ריסון לנדאו)

What is checked:
* `weak_damping_rate`: `γ = −ε_i/(∂ε_r/∂ω)` with `ε_i = π ω_p² f'/k²` and `∂ε_r/∂ω = 2/ω_p`
  equals `(π ω_p³/(2k²)) f'`.
* `maxwell_slope`: `d/dv [C exp(−v²/(2s))] = −(v/s) · C exp(−v²/(2s))`.
* `sqrt_pi_8`: `π/(2√(2π)) = √(π/8)`, the constant of Landau's formula, and
  `landau_prefactor`: `(π ω³/(2k²))·(ω/k)/(ω λ)²·1/(√(2π) ω λ) = √(π/8)·ω/(kλ)³`.
* `bohm_gross_exponent`: `(1 + 3x²)/(2x²) = 1/(2x²) + 3/2`.
* `sqrt_pi_8_bounds`: `0.626 < √(π/8) < 0.627`.
* `example_05`: `0.6266·8·0.0302` lies between 0.151 and 0.152 (the `kλ_D = 0.5` estimate,
  with `e^{−3.5} ≈ 0.0302` as an input).
* `debye_lab`, `plasma_freq_lab`, `efold_time`: the laboratory numbers (n = 1e16 m⁻³, T = 2 eV):
  `λ_D` between 0.105 and 0.106 mm, `ω_p` between 5.64e9 and 5.65e9 s⁻¹, and `1/(0.0126 ω_p)`
  between 14.0 and 14.1 ns.

**No experimental axiom.** The article quotes no measured value with an uncertainty: the
Malmberg–Wharton experiment is described qualitatively, and the "exact" roots (1.416, −0.153;
1.160, −0.0126) come from a numerical solution of the dispersion relation, not from data.
SI constants are exact or CODATA inputs.

Not checked: the Vlasov linearisation in complex form, the Landau contour argument, the
expansion that gives `ε_r`, the numerical roots and the nonlinear (O'Neil, Mouhot–Villani)
results.
-/

namespace WikiPhysics.LandauDamping

noncomputable section

theorem weak_damping_rate (ωp k f' : ℝ) (hω : ωp ≠ 0) (hk : k ≠ 0) :
    -(Real.pi * ωp ^ 2 * f' / k ^ 2) / (2 / ωp) * (-1) = Real.pi * ωp ^ 3 / (2 * k ^ 2) * f' := by
  first | (field_simp; ring) | field_simp

theorem maxwell_slope (C s v : ℝ) (hs : s ≠ 0) :
    HasDerivAt (fun v : ℝ => C * Real.exp (-v ^ 2 / (2 * s)))
      (-(v / s) * (C * Real.exp (-v ^ 2 / (2 * s)))) v := by
  have h1 : HasDerivAt (fun v : ℝ => -v ^ 2 / (2 * s)) (-(2 * v) / (2 * s)) v := by
    have := ((hasDerivAt_pow 2 v).neg).div_const (2 * s)
    simpa using this
  have h2 := (h1.exp).const_mul C
  convert h2 using 1
  first | (field_simp; ring) | field_simp | ring

theorem sqrt_pi_8 : Real.pi / (2 * Real.sqrt (2 * Real.pi)) = Real.sqrt (Real.pi / 8) := by
  have hp : 0 < Real.pi := Real.pi_pos
  have hs : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hsq : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
  have hnn : 0 ≤ Real.pi / (2 * Real.sqrt (2 * Real.pi)) := by positivity
  rw [← Real.sqrt_sq hnn]
  congr 1
  rw [div_pow, mul_pow, hsq]
  first | (field_simp; ring) | field_simp

theorem landau_prefactor (ω k lam : ℝ) (hω : ω ≠ 0) (hk : k ≠ 0) (hl : lam ≠ 0) :
    Real.pi * ω ^ 3 / (2 * k ^ 2) * ((ω / k) / (ω * lam) ^ 2) *
        (1 / (Real.sqrt (2 * Real.pi) * (ω * lam)))
      = Real.pi / (2 * Real.sqrt (2 * Real.pi)) * (ω / (k * lam) ^ 3) := by
  have hs : Real.sqrt (2 * Real.pi) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (by have := Real.pi_pos; positivity))
  first | (field_simp; ring) | field_simp

theorem bohm_gross_exponent (x : ℝ) (hx : x ≠ 0) :
    (1 + 3 * x ^ 2) / (2 * x ^ 2) = 1 / (2 * x ^ 2) + 3 / 2 := by
  first | (field_simp; ring) | field_simp

theorem sqrt_pi_8_bounds : (0.626 : ℝ) < Real.sqrt (Real.pi / 8) ∧
    Real.sqrt (Real.pi / 8) < (0.627 : ℝ) := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  constructor
  · rw [show (0.626 : ℝ) = Real.sqrt (0.626 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by nlinarith)
  · rw [show (0.627 : ℝ) = Real.sqrt (0.627 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)

theorem example_05 : (0.151 : ℝ) < 0.6266 * 8 * 0.0302 ∧ 0.6266 * 8 * 0.0302 < (0.152 : ℝ) := by
  constructor <;> norm_num

def eps0 : ℝ := 8.8541878128e-12
def qe : ℝ := 1.602176634e-19
def me : ℝ := 9.1093837015e-31

/-- `λ_D² = ε₀ (kT/e)/(n e)` with `kT/e = 2 V`, `n = 1e16`. -/
theorem debye_lab :
    (0.105e-3 : ℝ) ^ 2 < eps0 * 2 / (1e16 * qe) ∧ eps0 * 2 / (1e16 * qe) < (0.106e-3 : ℝ) ^ 2 := by
  unfold eps0 qe
  constructor <;> norm_num

theorem plasma_freq_lab :
    (5.64e9 : ℝ) ^ 2 < 1e16 * qe ^ 2 / (eps0 * me) ∧ 1e16 * qe ^ 2 / (eps0 * me) < (5.65e9 : ℝ) ^ 2 := by
  unfold eps0 qe me
  constructor <;> norm_num

theorem efold_time (ωp : ℝ) (h1 : (5.64e9 : ℝ) < ωp) (h2 : ωp < 5.65e9) :
    (14.0e-9 : ℝ) < 1 / (0.0126 * ωp) ∧ 1 / (0.0126 * ωp) < (14.1e-9 : ℝ) := by
  have hp : 0 < 0.0126 * ωp := by positivity
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

end

end WikiPhysics.LandauDamping
