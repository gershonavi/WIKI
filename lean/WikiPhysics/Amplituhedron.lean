import WikiPhysics.Basic

/-!
# Amplituhedron — positive geometry, spurious-pole cancellation, and a tree amplitude with measured αs

* Experimental axiom: strong coupling at the Z mass, PDG 2024 world average,
  αs(M_Z) = 0.1180 ± 0.0009.
* Propagated bar: the tree-level gg → gg squared matrix element at 90° in the centre-of-mass
  frame, summed over colours and helicities, (9/2) g⁴ (3 − tu/s² − su/t² − st/u²) with
  t = u = −s/2, equals (243/8) g⁴, and with g² = 4π αs it lies in [65.6, 68.2]. The tree-level
  gluon amplitudes of QCD coincide with those of N = 4 super-Yang–Mills, where the amplituhedron
  lives; but this is only a propagation of the αs bar, not a test of the amplituhedron conjecture.
  There is no experimental test of the amplituhedron.
* Theory (algebra): the canonical form of a segment; triangulation independence (a spurious
  pole at an interior point cancels); the Plücker relation of Gr(2,4); dim Gr(k,n) = k(n−k);
  the number of BCFW terms for NMHV, (n−3)(n−4)/2; helicity counting for six gluons.
-/

namespace WikiPhysics.Amplituhedron

def pdgAlphaS : Bar := ⟨0.1180 - 0.0009, 0.1180 + 0.0009⟩

axiom alphaS : ℝ
axiom alphaS_measured : pdgAlphaS.mem alphaS

/-- The gg → gg bracket at 90°: t = u = −s/2 gives 27/4. -/
theorem gggg_bracket_90 (s : ℝ) (hs : s ≠ 0) :
    3 - ((-s/2) * (-s/2)) / s^2 - (s * (-s/2)) / (-s/2)^2 - (s * (-s/2)) / (-s/2)^2 = 27/4 := by
  field_simp; ring

theorem gggg_90_value (a : ℝ) (ha : pdgAlphaS.mem a) :
    (65.6 : ℝ) ≤ 9/2 * (27/4) * (4 * Real.pi * a)^2 ∧
    9/2 * (27/4) * (4 * Real.pi * a)^2 ≤ (68.2 : ℝ) := by
  obtain ⟨h1, h2⟩ := ha
  have h1' : (0.1180 - 0.0009 : ℝ) ≤ a := h1
  have h2' : a ≤ (0.1180 + 0.0009 : ℝ) := h2
  have p1 := Real.pi_gt_d2
  have p2 := Real.pi_lt_d2
  have hpa : 3.14 * 0.1171 ≤ Real.pi * a := by nlinarith
  have hpa2 : Real.pi * a ≤ 3.15 * 0.1189 := by nlinarith
  have e : 9/2 * (27/4) * (4 * Real.pi * a)^2 = 486 * (Real.pi * a)^2 := by ring
  rw [e]
  constructor <;> nlinarith

/-- Canonical form of the segment [a,b]: 1/(x−a) − 1/(x−b) = (b−a)/((x−a)(b−x)). -/
theorem segment_form (a b x : ℝ) (ha : x - a ≠ 0) (hb : b - x ≠ 0) :
    1 / (x - a) - 1 / (x - b) = (b - a) / ((x - a) * (b - x)) := by
  have hb' : x - b ≠ 0 := by intro h; apply hb; linarith
  field_simp; ring

/-- Triangulation independence: the spurious pole at c cancels. -/
theorem triangulation (a b c x : ℝ) (ha : x - a ≠ 0) (hb : b - x ≠ 0) (hc : x - c ≠ 0) :
    (c - a) / ((x - a) * (c - x)) + (b - c) / ((x - c) * (b - x)) =
      (b - a) / ((x - a) * (b - x)) := by
  have hc' : c - x ≠ 0 := by intro h; apply hc; linarith
  field_simp; ring

/-- Plücker relation for the 2×4 minors. -/
theorem plucker (a1 a2 a3 a4 b1 b2 b3 b4 : ℝ) :
    let p : ℝ → ℝ → ℝ → ℝ → ℝ := fun x y u v => x * v - y * u
    p a1 a2 b1 b2 * p a3 a4 b3 b4 - p a1 a3 b1 b3 * p a2 a4 b2 b4
      + p a1 a4 b1 b4 * p a2 a3 b2 b3 = 0 := by
  intro p; simp only [p]; ring

theorem dim_gr24 : 2 * (4 - 2) = 4 := by norm_num
theorem dim_gr36 : 3 * (6 - 3) = 9 := by norm_num

theorem nmhv_bcfw_terms : (6 - 3) * (6 - 4) / 2 = 3 ∧ (7 - 3) * (7 - 4) / 2 = 6 ∧
    (8 - 3) * (8 - 4) / 2 = 10 := by norm_num

/-- Helicity counting for six gluons: 14 vanishing + 15 MHV + 15 anti-MHV + 20 NMHV = 64. -/
theorem six_gluon_helicities :
    2 * (1 + 6) + Nat.choose 6 2 + Nat.choose 6 4 + Nat.choose 6 3 = 2 ^ 6 := by decide

end WikiPhysics.Amplituhedron
