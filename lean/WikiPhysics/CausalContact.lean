import WikiPhysics.Basic

/-!
# Causal contact (מגע סיבתי)

**No experimental axiom.** Causal contact is a kinematic notion; the article's numbers
(a static universe of age 10 Gyr, the angular size of a causal patch on the CMB in a
matter-dominated universe) are evaluations of exact formulas. Exact checks:
* in a static (Minkowski) universe that began at `t = 0`, two observers at rest at `x_A`,
  `x_B` share an event in their common causal past (some event `(t₀ ≥ 0, x₀)` inside both
  past light cones at time `T`) iff `|x_A − x_B| ≤ 2cT`;
* hence for `T = 10 Gyr` the critical separation is 20 Gly (in units `c = 1`, Gyr, Gly);
* radiation era `a ∝ t^{1/2}`: the comoving horizon `∫₀ᵗ dt'/√t' = 2√t` (derivative of `2√t` is
  `1/√t`), so the proper particle horizon is `√t · 2√t · c = 2ct`;
* matter era: the patch angle `1/√(1+z)` at `z = 1090` is between 1.73° and 1.74°.
-/

namespace WikiPhysics.CausalContact

open Real

/-- Common causal past in a static universe of age `T`. -/
theorem common_past_iff (c T xA xB : ℝ) (hc : 0 < c) (hT : 0 ≤ T) :
    (∃ t₀ x₀ : ℝ, 0 ≤ t₀ ∧ t₀ ≤ T ∧ |x₀ - xA| ≤ c * (T - t₀) ∧ |x₀ - xB| ≤ c * (T - t₀))
      ↔ |xA - xB| ≤ 2 * c * T := by
  constructor
  · rintro ⟨t₀, x₀, h0, h1, hA, hB⟩
    have h := abs_sub_le xA x₀ xB
    rw [abs_sub_comm xA x₀] at h
    have : c * (T - t₀) ≤ c * T := by nlinarith
    linarith
  · intro h
    refine ⟨0, (xA + xB) / 2, le_refl 0, hT, ?_, ?_⟩
    · have e : (xA + xB) / 2 - xA = (xB - xA) / 2 := by ring
      rw [e, abs_div, abs_sub_comm]; norm_num; linarith
    · have e : (xA + xB) / 2 - xB = (xA - xB) / 2 := by ring
      rw [e, abs_div]; norm_num; linarith

theorem static_10Gyr : 2 * (1:ℝ) * 10 = 20 := by norm_num

/-- Radiation era: `d/dt (2√t) = 1/√t`. -/
theorem comoving_horizon_radiation (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s => 2 * Real.sqrt s) (1 / Real.sqrt t) t := by
  have h := (Real.hasDerivAt_sqrt ht.ne').const_mul 2
  convert h using 1
  have : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  field_simp

theorem particle_horizon_radiation (c t : ℝ) (ht : 0 ≤ t) :
    Real.sqrt t * (2 * Real.sqrt t) * c = 2 * c * t := by
  have h := Real.mul_self_sqrt ht
  calc Real.sqrt t * (2 * Real.sqrt t) * c = 2 * c * (Real.sqrt t * Real.sqrt t) := by ring
    _ = 2 * c * t := by rw [h]

/-- Patch angle at recombination, in degrees: `(180/π)/√1091`. -/
theorem cmb_patch_angle :
    (1.73:ℝ) < 180 / π / Real.sqrt 1091 ∧ 180 / π / Real.sqrt 1091 < 1.74 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have s1 : (33.03:ℝ) < Real.sqrt 1091 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have s2 : Real.sqrt 1091 < (33.031:ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hpi : 0 < π := Real.pi_pos
  have hs : 0 < Real.sqrt 1091 := by linarith
  rw [div_div]
  have hp : 0 < π * Real.sqrt 1091 := by positivity
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith [mul_lt_mul'' p2 s2 hpi.le hs.le]
  · rw [div_lt_iff₀ hp]; nlinarith [mul_lt_mul'' p1 s1 (by norm_num) (by norm_num)]

end WikiPhysics.CausalContact
