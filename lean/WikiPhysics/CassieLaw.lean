import WikiPhysics.Basic

/-!
# Cassie's law (חוק קאסי)

**No experimental axiom.** The article's numbers (apparent angles on a pillar array,
impalement pressure) are evaluations of the Cassie, Cassie–Baxter and Wenzel equations
with an illustrative geometry and the value `cos 110° ≈ −0.342` taken as input.

Exact checks of the derivations:
* `cassie_from_energy`: the energy change of advancing the contact line by `dx`,
  `dE = [f₁(γ_SL₁−γ_SV₁) + f₂(γ_SL₂−γ_SV₂) + γ cosθ*] dx`, vanishes with Young's law
  `γ_SV,i − γ_SL,i = γ cos θᵢ` exactly when `cos θ* = f₁ cos θ₁ + f₂ cos θ₂`;
* `cassie_baxter`: with air (`θ₂ = 180°`, `cos = −1`, `f₂ = 1 − φ`) the law becomes
  `φ(cos θ₁ + 1) − 1`; `cassie_baxter_more_repellent`: this never exceeds `cos θ₁`;
* `wenzel_cassie_crossover`: `r c = φ(c+1) − 1 ⇔ c = (φ−1)/(r−φ)`;
* pillar example (`a = 5`, `b = 15`, `h = 10` µm): `φ = 1/9`, `r = 17/9`, critical
  `cos θ_c = −1/2` (θ_c = 120°), Cassie–Baxter cosine `∈ (−0.9270, −0.9268)`, Wenzel cosine
  `∈ (−0.6461, −0.6459)`; impalement pressure `0.072·0.342·4a/(b²−a²) = 2462.4 Pa`.
-/

namespace WikiPhysics.CassieLaw

theorem cassie_from_energy (f1 f2 γ c1 c2 c : ℝ) (hγ : γ ≠ 0) :
    f1 * (-(γ * c1)) + f2 * (-(γ * c2)) + γ * c = 0 ↔ c = f1 * c1 + f2 * c2 := by
  constructor
  · intro h
    have : γ * (c - (f1 * c1 + f2 * c2)) = 0 := by linarith
    rcases mul_eq_zero.mp this with h1 | h1
    · exact absurd h1 hγ
    · linarith
  · intro h; rw [h]; ring

theorem cassie_baxter (φ c1 : ℝ) : φ * c1 + (1 - φ) * (-1) = φ * (c1 + 1) - 1 := by ring

theorem cassie_baxter_more_repellent (φ c : ℝ) (h0 : 0 ≤ φ) (h1 : φ ≤ 1) (hc : -1 ≤ c) :
    φ * (c + 1) - 1 ≤ c := by nlinarith

theorem wenzel_cassie_crossover (r φ c : ℝ) (h : r - φ ≠ 0) :
    r * c = φ * (c + 1) - 1 ↔ c = (φ - 1) / (r - φ) := by
  rw [eq_div_iff h]
  constructor <;> intro h1 <;> linarith

theorem pillar_geometry :
    (5:ℝ) ^ 2 / 15 ^ 2 = 1 / 9 ∧ 1 + 4 * (5:ℝ) * 10 / 15 ^ 2 = 17 / 9 ∧
      ((1:ℝ) / 9 - 1) / (17 / 9 - 1 / 9) = -1 / 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

theorem pillar_angles :
    (-0.9270:ℝ) < 1 / 9 * (-0.34202 + 1) - 1 ∧ (1:ℝ) / 9 * (-0.34202 + 1) - 1 < -0.9268 ∧
      (-0.6461:ℝ) < 17 / 9 * (-0.34202) ∧ (17:ℝ) / 9 * (-0.34202) < -0.6459 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

theorem impalement : (0.072:ℝ) * 0.342 * (4 * 5e-6) / (15e-6 ^ 2 - 5e-6 ^ 2) = 2462.4 := by
  norm_num

end WikiPhysics.CassieLaw
