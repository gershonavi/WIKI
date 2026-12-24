import WikiPhysics.Basic

/-!
# Ballistic coefficient — terminal velocity of a raindrop

The ballistic coefficient C_b = m/(C_d A) sets the drag deceleration a = ρ_air v²/(2 C_b).
At terminal velocity a = g, so v_t² = 2 g C_b / ρ_air. For a sphere of radius r and density ρ_w,
C_b = (4/3) ρ_w r / C_d.

* Experimental axiom: terminal velocity of a 2.0 mm water drop in air at 20 °C and 1013 hPa,
  6.49 m/s (Gunn and Kinzer 1949), with *our* bar ± 0.03 m/s.
* `quadratic_drag_brackets`: with C_d anywhere between 0.45 and 0.6 (the range for spheres and
  slightly flattened drops near Re ≈ 860) the theory brackets the bar: C_d = 0.6 gives a lower
  speed and C_d = 0.45 a higher one. This is a **weak** check: C_d is not derived, only bounded.
* `stokes_excluded`: Stokes' law (drag linear in v), which is valid only for Re ≪ 1, would give
  about 120 m/s, far outside the bar.
* `lb_per_in2`: 1 lb/in² = 0.45359237 kg / (0.0254 m)² ≈ 703.0696 kg/m² (exact definitions).
-/

namespace WikiPhysics.BallisticCoefficient

def gAcc : ℝ := 9.81
def rhoW : ℝ := 998.2
def rhoA : ℝ := 1.204
def r : ℝ := 0.001
def muA : ℝ := 1.81e-5

/-- v_t² from quadratic drag with drag coefficient `cd`. -/
noncomputable def vtSq (cd : ℝ) : ℝ := 2 * gAcc * (4 / 3 * rhoW * r / cd) / rhoA

noncomputable def vStokes : ℝ := 2 / 9 * (rhoW - rhoA) * gAcc * r ^ 2 / muA

def barV : Bar := ⟨6.49 - 0.03, 6.49 + 0.03⟩
axiom vt : ℝ
axiom vt_measured : barV.mem vt

theorem quadratic_drag_brackets :
    vtSq 0.6 < barV.lo ^ 2 ∧ barV.hi ^ 2 < vtSq 0.45 := by
  unfold vtSq gAcc rhoW r rhoA barV
  constructor <;> norm_num

theorem stokes_excluded : ¬ barV.mem vStokes := by
  unfold Bar.mem vStokes rhoW rhoA gAcc r muA barV
  rintro ⟨-, h⟩; norm_num at h

theorem lb_per_in2 : (703.0695 : ℝ) < 0.45359237 / 0.0254 ^ 2 ∧
    (0.45359237 : ℝ) / 0.0254 ^ 2 < 703.0696 := by
  constructor <;> norm_num

end WikiPhysics.BallisticCoefficient
