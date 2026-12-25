import WikiPhysics.Basic

/-!
# Center of pressure (fluid mechanics) (מרכז לחץ (מכניקת זורמים))

**No experimental axiom.** The examples (a 10 m dam, a submerged gate, the thin-airfoil
pitching moment of a NACA 2412 profile) are exact or model calculations, not comparisons
with a measurement. Exact checks:
* vertical wall of depth `H` and width `w`: force `∫₀ᴴ ρ g w y dy = ρ g w H²/2`, moment about
  the surface `∫₀ᴴ ρ g w y² dy = ρ g w H³/3`, so the centre of pressure is at depth `2H/3`;
* for `H = 10 m`, `ρ = 998`, `g = 9.81`: 489 519 N per metre of width;
* submerged vertical rectangle from depth `a` to `a + h`: `y_cp = y_c + h²/(12 y_c)` with
  `y_c = a + h/2`;
* airfoil: if `C_m,LE = −(x_cp/c) C_L` and `C_m,LE = C_m,c/4 − C_L/4`, then
  `x_cp/c = 1/4 − C_m,c/4 / C_L`; with `C_m,c/4 = −0.0531` and `C_L = 0.5`, `x_cp/c = 0.3562` (between 0.356 and 0.357).
-/

namespace WikiPhysics.CenterOfPressure

theorem wall_force (ρ g w H : ℝ) : ∫ y in (0:ℝ)..H, ρ * g * w * y = ρ * g * w * H ^ 2 / 2 := by
  rw [intervalIntegral.integral_const_mul, integral_id]; ring

theorem wall_moment (ρ g w H : ℝ) : ∫ y in (0:ℝ)..H, ρ * g * w * y ^ 2 = ρ * g * w * H ^ 3 / 3 := by
  rw [intervalIntegral.integral_const_mul, integral_pow]; ring

theorem wall_cp (ρ g w H : ℝ) (hρ : ρ ≠ 0) (hg : g ≠ 0) (hw : w ≠ 0) (hH : H ≠ 0) :
    (ρ * g * w * H ^ 3 / 3) / (ρ * g * w * H ^ 2 / 2) = 2 * H / 3 := by
  field_simp; ring

theorem dam_example : (998:ℝ) * 9.81 * 1 * 10 ^ 2 / 2 = 489519 := by norm_num

theorem gate_cp (a h : ℝ) (hc : a + h / 2 ≠ 0) (hh : h ≠ 0) :
    (∫ y in a..(a + h), y ^ 2) / (∫ y in a..(a + h), y) = (a + h / 2) + h ^ 2 / (12 * (a + h / 2)) := by
  rw [integral_pow, integral_id]
  have h2 : ((a + h) ^ 2 - a ^ 2) / 2 = h * (a + h / 2) := by ring
  rw [h2]
  field_simp
  ring

theorem airfoil_cp (Cm CL x : ℝ) (hCL : CL ≠ 0) (h : -(x * CL) = Cm - CL / 4) :
    x = 1 / 4 - Cm / CL := by
  field_simp; linarith

theorem naca2412 : (0.356:ℝ) < 1 / 4 - (-0.0531) / 0.5 ∧ (1 / 4 - (-0.0531) / 0.5 : ℝ) < 0.357 := by
  constructor <;> norm_num

end WikiPhysics.CenterOfPressure
