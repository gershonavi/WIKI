import WikiPhysics.Basic

/-!
# Green's 1828 Essay — image charges, area by boundary integral, and the shielding theorem tested

* Experimental axiom: Williams, Faller and Hill (1971), null test of Coulomb's law with concentric
  conducting shells: writing the force law as 1/r^(2+q), q = (2.7 ± 3.1) × 10⁻¹⁶.
  Green's theory (exact inverse square, no field inside a charged closed conductor) predicts
  q = 0, which lies inside the bar (`within_error_bar`). This is a genuine null test of the
  shielding theorem stated in the Essay. Deviations q ≥ 10⁻¹⁵ are excluded.
* Experimental axiom: vacuum permittivity, CODATA 2022, ε₀ = 8.8541878188(14) × 10⁻¹² F/m.
  Propagated only: the capacitance of an isolated sphere the size of the Earth, 4πε₀R, lies in
  [7.08, 7.11] × 10⁻⁴ F, and a Leyden jar modelled as a parallel-plate capacitor
  (A = 0.05 m², d = 2 mm, εr = 6) has C in [1.328, 1.329] nF.
* Theory (algebra): the image-charge identity for a grounded sphere; the shoelace area of a triangle.
-/

namespace WikiPhysics.GreenEssay

def wfh1971 : Bar := ⟨2.7e-16 - 3.1e-16, 2.7e-16 + 3.1e-16⟩

axiom qExponent : ℝ
axiom qExponent_measured : wfh1971.mem qExponent

theorem within_error_bar : wfh1971.mem 0 := by
  constructor <;> norm_num [wfh1971]

theorem large_deviation_excluded : ¬ wfh1971.mem 1e-15 := by
  rintro ⟨_, h⟩
  have h' : (1e-15 : ℝ) ≤ 2.7e-16 + 3.1e-16 := h
  norm_num at h'

def codataEps0 : Bar := ⟨8.8541878188e-12 - 0.0000000014e-12, 8.8541878188e-12 + 0.0000000014e-12⟩

axiom eps0 : ℝ
axiom eps0_measured : codataEps0.mem eps0

theorem earth_capacitance (e : ℝ) (he : codataEps0.mem e) :
    (7.08e-4 : ℝ) ≤ 4 * Real.pi * e * 6.371e6 ∧ 4 * Real.pi * e * 6.371e6 ≤ (7.11e-4 : ℝ) := by
  obtain ⟨h1, h2⟩ := he
  have h1' : (8.8541878188e-12 - 0.0000000014e-12 : ℝ) ≤ e := h1
  have h2' : e ≤ (8.8541878188e-12 + 0.0000000014e-12 : ℝ) := h2
  have p1 := Real.pi_gt_d2
  have p2 := Real.pi_lt_d2
  constructor <;> nlinarith

theorem leyden_jar (e : ℝ) (he : codataEps0.mem e) :
    (1.328e-9 : ℝ) ≤ e * 6 * 0.05 / 0.002 ∧ e * 6 * 0.05 / 0.002 ≤ (1.329e-9 : ℝ) := by
  obtain ⟨h1, h2⟩ := he
  have h1' : (8.8541878188e-12 - 0.0000000014e-12 : ℝ) ≤ e := h1
  have h2' : e ≤ (8.8541878188e-12 + 0.0000000014e-12 : ℝ) := h2
  constructor
  · rw [le_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_le_iff₀ (by norm_num)]; nlinarith

/-- Image charge for a grounded sphere: the squared distance from a point on the sphere
(radius a, angle with cosine c) to the image point a²/d is (a/d)² times its squared distance
to the charge at d. Hence q/r₁ − (a/d) q / r₂ = 0 on the sphere. -/
theorem image_identity (a d c : ℝ) (hd : d ≠ 0) :
    a^2 + (a^2/d)^2 - 2 * a * (a^2/d) * c = (a/d)^2 * (a^2 + d^2 - 2 * a * d * c) := by
  field_simp; ring

/-- Example a = 1, d = 2: image charge −q/2 at distance 1/2. -/
theorem image_example : -(1:ℝ)/2 = -(1/2) ∧ (1:ℝ)^2/2 = 1/2 := by norm_num

/-- Shoelace (Green's theorem in the plane) for the triangle (0,0), (4,0), (0,3): area 6. -/
theorem shoelace_triangle :
    (1/2 : ℝ) * ((0 * 0 - 4 * 0) + (4 * 3 - 0 * 0) + (0 * 0 - 0 * 3)) = 6 := by norm_num

/-- 1D Green's second identity, pointwise form: (φψ' − ψφ')' = φψ'' − ψφ''. -/
theorem green_second_1d (f g f' g' f'' g'' : ℝ) :
    (f' * g' + f * g'') - (g' * f' + g * f'') = f * g'' - g * f'' := by ring

end WikiPhysics.GreenEssay
