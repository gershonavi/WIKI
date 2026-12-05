import WikiPhysics.Basic

/-!
# Graphane

Checks for the Hebrew article "גרפאן":

* ideal sp³ geometry: `cos θ = −1/3` gives `sin θ = 2√2/3`; the in-plane lattice constant of chair
  graphane is `a = √3 · d · sin θ = (2√6/3) d`, between 2.48 and 2.49 Å for `d = 1.52 Å`; the
  sublattices are `d/3 ≈ 0.51 Å` apart in height;
* graphene `a = √3 · 1.42 Å` is between 2.459 and 2.460 Å, so the ideal expansion is below 1 %,
  and the computed 2.54 Å is a 3–4 % expansion — not 30 %;
* hydrogen mass fraction of (CH)ₙ: 7.74–7.75 %;
* photon wavelengths `hc/E` at the band gaps 3.5 eV (354 nm) and 5.4 eV (230 nm): ultraviolet,
  so graphane is transparent to visible light.
-/

namespace WikiPhysics.Graphane

open WikiPhysics

/-- `sin² θ = 1 − cos² θ = 8/9` for the tetrahedral angle. -/
theorem tetra_sin_sq : 1 - (-1 / 3 : ℝ) ^ 2 = 8 / 9 := by norm_num

theorem sin_tetra : Real.sqrt (8 / 9) = 2 * Real.sqrt 2 / 3 := by
  have h : (2 * Real.sqrt 2 / 3) ^ 2 = 8 / 9 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [← h, Real.sqrt_sq (by positivity)]

/-- `√3 · (2√2/3) = 2√6/3`. -/
theorem factor : Real.sqrt 3 * (2 * Real.sqrt 2 / 3) = 2 * Real.sqrt 6 / 3 := by
  have : Real.sqrt 6 = Real.sqrt 3 * Real.sqrt 2 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  rw [this]; ring

theorem lattice_ideal : 2.48 < 2 * Real.sqrt 6 / 3 * 1.52 ∧ 2 * Real.sqrt 6 / 3 * 1.52 < 2.49 := by
  have s1 : (2.4494 : ℝ) < Real.sqrt 6 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have s2 : Real.sqrt 6 < 2.4495 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> nlinarith

/-- Height difference of the two sublattices: `d · |cos θ| = d/3`. -/
theorem buckle : (0.50 : ℝ) < 1.52 / 3 ∧ (1.52 : ℝ) / 3 < 0.51 := by norm_num

theorem graphene_a : 2.459 < Real.sqrt 3 * 1.42 ∧ Real.sqrt 3 * 1.42 < 2.460 := by
  have s1 : (1.7320 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have s2 : Real.sqrt 3 < 1.7321 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> nlinarith

/-- The computed chair lattice constant 2.54 Å against graphene's 2.46 Å: a 3–4 % expansion. -/
theorem expansion : (1.03 : ℝ) < 2.54 / 2.46 ∧ (2.54 : ℝ) / 2.46 < 1.04 ∧ (2.54 : ℝ) / 2.46 < 1.3 := by
  norm_num

/-- Hydrogen mass fraction `1.008/(12.011 + 1.008)`. -/
theorem hydrogen_fraction : (0.0774 : ℝ) < 1.008 / (12.011 + 1.008) ∧
    (1.008 : ℝ) / (12.011 + 1.008) < 0.0775 := by norm_num

/-- Photon wavelength at the gap, `λ = hc/(E e)` in metres. -/
theorem gap_wavelengths :
    354e-9 < h * c / (3.5 * e) ∧ h * c / (3.5 * e) < 355e-9 ∧
    229e-9 < h * c / (5.4 * e) ∧ h * c / (5.4 * e) < 230e-9 := by
  unfold h c e; norm_num

end WikiPhysics.Graphane
