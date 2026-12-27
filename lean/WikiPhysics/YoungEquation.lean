import WikiPhysics.Basic

/-!
# Young's equation (משוואת יאנג)

Checks of the derivations and worked examples of the article.

* **Virtual displacement**: `dE = (γ_SL − γ_SG) dx + γ cos θ dx = 0` for every `dx` is equivalent to
  Young's equation `γ cos θ = γ_SG − γ_SL`.
* **Two-dimensional drop of fixed area**: with `D(θ) = θ − sin θ cos θ`, the stationarity condition
  `(γ − Δ cos θ) D = (γ θ − Δ sin θ) sin² θ` holds at `Δ = γ cos θ` for any `θ` (using only
  `sin² + cos² = 1`), i.e. the Young angle is a critical point of the surface energy.
* **Young–Dupré**: with Young's equation, `W = γ_SG + γ − γ_SL = γ(1 + cos θ)` and the spreading
  coefficient `S = γ_SG − γ_SL − γ = γ(cos θ − 1) ≤ 0`.
* **Worked numbers** (our rounded inputs, `cos 110° ≈ −0.342`, `γ = 72.8 mN/m`):
  `W ≈ 47.9 mJ/m²`; Cassie–Baxter with `f = 0.1`: `cos θ* = −0.9342`; Wenzel with `r = 1.5`:
  `cos θ* = −0.513`; Jurin height `2γ/(ρ g r)` for `r = 0.5 mm`: between 29.7 and 29.8 mm;
  Wilhelmy force on a 40.4 mm perimeter: 2.94 mN.
* **Tadmor's relation** is not checked.

**No experimental axiom**: the article quotes typical contact angles and the surface tension of
water only as illustrative inputs.
-/

namespace WikiPhysics.YoungEquation

theorem virtual_displacement (gSL gSG g c : ℝ) :
    (∀ dx : ℝ, (gSL - gSG) * dx + g * c * dx = 0) ↔ g * c = gSG - gSL := by
  constructor
  · intro h; have h1 := h 1; simp only [mul_one] at h1; linarith
  · intro h dx; linear_combination dx * h

theorem drop_stationary (g θ s c : ℝ) (h : s ^ 2 + c ^ 2 = 1) :
    (g - g * c * c) * (θ - s * c) = (g * θ - g * c * s) * s ^ 2 := by
  linear_combination (-(g * (θ - s * c))) * h

theorem young_dupre (gSG gSL g c : ℝ) (hY : g * c = gSG - gSL) :
    gSG + g - gSL = g * (1 + c) := by linarith

theorem spreading (gSG gSL g c : ℝ) (hY : g * c = gSG - gSL) (hg : 0 ≤ g) (hc : c ≤ 1) :
    gSG - gSL - g = g * (c - 1) ∧ gSG - gSL - g ≤ 0 := by
  constructor
  · linarith
  · nlinarith

theorem work_ptfe : 47.8 < (72.8 : ℝ) * (1 + -0.342) ∧ (72.8 : ℝ) * (1 + -0.342) < 48.0 := by
  constructor <;> norm_num

theorem cassie : (0.1 : ℝ) * (-0.342 + 1) - 1 = -0.9342 := by norm_num

theorem wenzel : (1.5 : ℝ) * (-0.342) = -0.513 := by norm_num

theorem jurin : 0.0297 < 2 * (0.0728 : ℝ) / (998 * 9.81 * 0.0005) ∧
    2 * (0.0728 : ℝ) / (998 * 9.81 * 0.0005) < 0.0298 := by
  constructor <;> norm_num

theorem wilhelmy : (0.0728 : ℝ) * (2 * (20e-3 + 0.2e-3)) = 2.94112e-3 := by norm_num

end WikiPhysics.YoungEquation
