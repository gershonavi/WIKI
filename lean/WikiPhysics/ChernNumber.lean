import Mathlib

/-!
# Chern number — מספר צ'רן

* `spin_half_curvature`: d/dθ (−(1 − cosθ)/2) = −sinθ/2; `spin_half_chern`: total −1.
* `count_*`: the four-point count for the two-band lattice model at m = 1, −1, 3.
* `hofstadter`: solutions of r = 3s + t with |t| ≤ 3/2, their uniqueness, and the band numbers 1, −2, 1.
* `link_phases_cancel`: the plaquette product is unchanged by phases of modulus one.
* `hall_units`: (1/ħ)·2πC/(2π)² = C/h with h = 2πħ.

One experimental axiom: ν = 0.99 ± 0.05 (Aidelsburger et al., arXiv:1407.4205, published bar).
`only_one_integer`: the only integer inside the bar is 1. The integrality of C in general is argued in the
article, not proved here.
-/

namespace WikiPhysics.ChernNumber

noncomputable section

open Real ComplexConjugate

theorem spin_half_curvature (t : ℝ) :
    HasDerivAt (fun s => -(1 / 2) * (1 - Real.cos s)) (-(1 / 2) * Real.sin t) t := by
  have h := ((Real.hasDerivAt_cos t).const_sub 1).const_mul (-(1 / 2) : ℝ)
  have e : -(1 / 2) * Real.sin t = -(1 / 2) * -(-Real.sin t) := by ring
  rw [e]
  exact h

theorem spin_half_chern : 1 / (2 * π) * (-(1 / 2)) * (4 * π) = -1 := by
  have hp : π ≠ 0 := Real.pi_ne_zero
  first | (field_simp; ring) | field_simp | (field_simp; norm_num)

/-- ½ Σ χ·sgn(d_z) over (0,0), (0,π), (π,0), (π,π) with signs χ = +,−,−,+ -/
def count (m : ℚ) : ℚ :=
  1 / 2 * ((if 0 < m + 2 then 1 else -1) - (if 0 < m then 1 else -1) - (if 0 < m then 1 else -1)
    + (if 0 < m - 2 then 1 else -1))

theorem count_one : count 1 = -1 := by unfold count; norm_num
theorem count_neg_one : count (-1) = 1 := by unfold count; norm_num
theorem count_three : count 3 = 0 := by unfold count; norm_num
theorem count_neg_three : count (-3) = 0 := by unfold count; norm_num

theorem hofstadter :
    (1 : ℤ) = 3 * 0 + 1 * 1 ∧ (2 : ℤ) = 3 * 1 + 1 * (-1) ∧ (3 : ℤ) = 3 * 1 + 1 * 0 ∧
      (1 : ℤ) + ((-1) - 1) + (0 - (-1)) = 0 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem hofstadter_unique (s t : ℤ) (h : (2 : ℤ) = 3 * s + t) (h1 : -1 ≤ t) (h2 : t ≤ 1) : t = -1 := by
  omega

/-- phases ā·a = 1 drop out of the product of overlaps around a plaquette -/
theorem link_phases_cancel (a b c d z1 z2 z3 z4 : ℂ) (ha : conj a * a = 1) (hb : conj b * b = 1)
    (hc : conj c * c = 1) (hd : conj d * d = 1) :
    (conj a * z1 * b) * (conj b * z2 * c) * (conj c * z3 * d) * (conj d * z4 * a) = z1 * z2 * z3 * z4 := by
  calc (conj a * z1 * b) * (conj b * z2 * c) * (conj c * z3 * d) * (conj d * z4 * a)
      = (conj a * a) * (conj b * b) * (conj c * c) * (conj d * d) * (z1 * z2 * z3 * z4) := by ring
    _ = z1 * z2 * z3 * z4 := by rw [ha, hb, hc, hd]; ring

theorem hall_units (C hb : ℝ) (h : hb ≠ 0) :
    1 / hb * (2 * π * C / (2 * π) ^ 2) = C / (2 * π * hb) := by
  have hp : π ≠ 0 := Real.pi_ne_zero
  first | (field_simp; ring) | field_simp

/-- measured Chern number of the lowest Hofstadter band -/
axiom nu : ℝ
/-- 0.99 ± 0.05 -/
axiom nu_bar : |nu - 0.99| ≤ 0.05

theorem one_within_error_bar : |(1 : ℝ) - 0.99| ≤ 0.05 := by
  rw [abs_le]; constructor <;> norm_num

theorem only_one_integer (n : ℤ) (h : |(n : ℝ) - 0.99| ≤ 0.05) : n = 1 := by
  obtain ⟨a, b⟩ := abs_le.mp h
  have l : (0 : ℝ) < n := by linarith
  have u : (n : ℝ) < 2 := by linarith
  have l' : (0 : ℤ) < n := by exact_mod_cast l
  have u' : n < (2 : ℤ) := by exact_mod_cast u
  omega

theorem trivial_band_excluded : nu ≠ 0 := by
  intro h
  have b := (abs_le.mp nu_bar).1
  rw [h] at b
  norm_num at b

end

end WikiPhysics.ChernNumber
