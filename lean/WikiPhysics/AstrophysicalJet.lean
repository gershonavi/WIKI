import WikiPhysics.Basic

/-!
# Astrophysical jets — superluminal motion in GRS 1915+105

* Experimental axioms (Mirabel & Rodríguez 1994, Nature 371, 46; VLA, ejection of
  1994 March 19): proper motion of the approaching blob μ_a = 17.6 ± 0.4 mas/day and of the
  receding blob μ_r = 9.0 ± 0.1 mas/day.
* Theory: for twin ejecta with speed βc at angle θ to the line of sight at distance d,
  μ_{a,r} = β sin θ · c / (d (1 ∓ β cos θ)). Hence (μ_a − μ_r)/(μ_a + μ_r) = β cos θ,
  independent of the distance (proved below as an identity).
* Propagated: β cos θ ∈ [0.30, 0.34]. This is propagation of the two bars.
* Exclusions: a non-relativistic or perpendicular ejection (β cos θ = 0, equal proper motions)
  is excluded; and β cos θ < 1 always holds here (consistency only).
-/

namespace WikiPhysics.AstrophysicalJet

def muApproach : Bar := ⟨17.6 - 0.4, 17.6 + 0.4⟩
def muRecede : Bar := ⟨9.0 - 0.1, 9.0 + 0.1⟩

axiom μa : ℝ
axiom μa_measured : muApproach.mem μa
axiom μr : ℝ
axiom μr_measured : muRecede.mem μr

noncomputable def betaCos (a r : ℝ) : ℝ := (a - r) / (a + r)

/-- Distance-free identity: with μ = K/(1 ∓ x), (μa − μr)/(μa + μr) = x. -/
theorem betaCos_identity (K x : ℝ) (hK : K ≠ 0) (h1 : 1 - x ≠ 0) (h2 : 1 + x ≠ 0) :
    betaCos (K / (1 - x)) (K / (1 + x)) = x := by
  have e1 : K / (1 - x) * (1 - x) = K := div_mul_cancel₀ K h1
  have e2 : K / (1 + x) * (1 + x) = K := div_mul_cancel₀ K h2
  have hs : K / (1 - x) + K / (1 + x) ≠ 0 := by
    intro hs
    have h2K : 2 * K = (K / (1 - x) + K / (1 + x)) * ((1 - x) * (1 + x)) := by
      linear_combination (-(1 + x)) * e1 + (-(1 - x)) * e2
    rw [hs, zero_mul] at h2K
    exact hK (by linarith)
  unfold betaCos
  rw [div_eq_iff hs]
  linear_combination e1 - e2

theorem betaCos_within (a r : ℝ) (ha : muApproach.mem a) (hr : muRecede.mem r) :
    (0.30 : ℝ) ≤ betaCos a r ∧ betaCos a r ≤ (0.34 : ℝ) := by
  obtain ⟨a1, a2⟩ := ha
  obtain ⟨r1, r2⟩ := hr
  have a1' : (17.6 - 0.4 : ℝ) ≤ a := a1
  have a2' : a ≤ (17.6 + 0.4 : ℝ) := a2
  have r1' : (9.0 - 0.1 : ℝ) ≤ r := r1
  have r2' : r ≤ (9.0 + 0.1 : ℝ) := r2
  have hpos : (0 : ℝ) < a + r := by linarith
  unfold betaCos
  constructor
  · rw [le_div_iff₀ hpos]; linarith
  · rw [div_le_iff₀ hpos]; linarith

theorem symmetric_excluded (a r : ℝ) (ha : muApproach.mem a) (hr : muRecede.mem r) :
    betaCos a r ≠ 0 := by
  intro h; have := (betaCos_within a r ha hr).1; rw [h] at this; norm_num at this

theorem subluminal_consistent (a r : ℝ) (ha : muApproach.mem a) (hr : muRecede.mem r) :
    betaCos a r < 1 := by
  have := (betaCos_within a r ha hr).2; linarith

/-- Maximum apparent speed: β sinθ/(1 − β cosθ) at cosθ = β equals γβ; here its square:
β²(1 − β²)/(1 − β²)² = β²/(1 − β²) = γ²β². -/
theorem max_apparent_sq (b : ℝ) (hb : b ^ 2 ≠ 1) :
    b ^ 2 * (1 - b ^ 2) / (1 - b ^ 2) ^ 2 = b ^ 2 / (1 - b ^ 2) := by
  have h : 1 - b ^ 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hb)
  rw [pow_two (1 - b ^ 2), mul_div_mul_right _ _ h]

end WikiPhysics.AstrophysicalJet
