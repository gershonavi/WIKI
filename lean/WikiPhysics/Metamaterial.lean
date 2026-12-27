import Mathlib

/-!
# Metamaterial — מטא-חומר

Checks of the formulas and worked numbers in the article.

* `layer_homogenization`: the second-order expansion of the two-layer Bloch relation equals
  k²(d₁+d₂)(n₁²d₁+n₂²d₂), so the effective permittivity is the volume average (`layer_eps`).
  The Bloch relation itself and the size of the neglected fourth-order terms are not proved.
* `layer_example`: ½·1 + ½·2.25 = 1.625, its root is between 1.2747 and 1.2748 (n ≈ 1.27475);
  the perpendicular value is 18/13.
* `hyperbolic_example`: ε = −5.1 and 2.25 in equal parts give −1.425 and a value between 8.05 and 8.06.
* `ring_zero`: μ(ω) = 1 − Fω²/(ω²−ω₀²) vanishes when ω²(1−F) = ω₀²;
  `ring_example`: 5/√0.75 is between 5.773 and 5.774.
* `double_negative_example`: at 5.4 GHz ε is in (−1.85, −1.84), μ in (−0.753, −0.752),
  and εμ is between 1.17² and 1.18².
* `effective_mass`, `effective_mass_example`: the mass-in-shell formula solves the equation of motion;
  for m = M, ω = 1.2 ω₀ it gives −14/11 of M (−1.27 M).
* `metasurface_example`, `snell_example`: the two refraction sines.

No experimental axiom: all numbers are design parameters of illustrative lossless models.
-/

namespace WikiPhysics.Metamaterial

noncomputable section

theorem layer_homogenization (k n1 n2 d1 d2 : ℝ) (h1 : n1 ≠ 0) (h2 : n2 ≠ 0) :
    (k * n1 * d1) ^ 2 + (k * n2 * d2) ^ 2 + (n1 / n2 + n2 / n1) * ((k * n1 * d1) * (k * n2 * d2))
      = k ^ 2 * ((d1 + d2) * (n1 ^ 2 * d1 + n2 ^ 2 * d2)) := by
  have e : (n1 / n2 + n2 / n1) * ((k * n1 * d1) * (k * n2 * d2))
      = k ^ 2 * d1 * d2 * (n1 ^ 2 + n2 ^ 2) := by
    first | (field_simp; ring) | field_simp
  rw [e]; ring

theorem layer_eps (n1 n2 d1 d2 : ℝ) (h : d1 + d2 ≠ 0) :
    (d1 + d2) * (n1 ^ 2 * d1 + n2 ^ 2 * d2) / (d1 + d2) ^ 2
      = (d1 / (d1 + d2)) * n1 ^ 2 + (d2 / (d1 + d2)) * n2 ^ 2 := by
  first | (field_simp; ring) | field_simp

theorem layer_example :
    (1 / 2 : ℝ) * 1 ^ 2 + 1 / 2 * 1.5 ^ 2 = 1.625 ∧ (1.2747 : ℝ) < Real.sqrt 1.625 ∧
      Real.sqrt 1.625 < 1.2748 ∧ 1 / ((1 / 2 : ℝ) / 1 + (1 / 2) / 2.25) = 18 / 13 := by
  refine ⟨by norm_num, ?_, ?_, by norm_num⟩
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem hyperbolic_example :
    (1 / 2 : ℝ) * (-5.1) + 1 / 2 * 2.25 = -1.425 ∧
      (8.05 : ℝ) < 1 / ((1 / 2) / (-5.1) + (1 / 2) / 2.25) ∧
      1 / ((1 / 2) / (-5.1) + (1 / 2) / 2.25) < (8.06 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

theorem ring_zero (F w w0 : ℝ) (h : w ^ 2 * (1 - F) = w0 ^ 2) (hd : w ^ 2 - w0 ^ 2 ≠ 0) :
    1 - F * w ^ 2 / (w ^ 2 - w0 ^ 2) = 0 := by
  have : F * w ^ 2 = w ^ 2 - w0 ^ 2 := by linarith
  rw [this, div_self hd]; norm_num

theorem ring_example :
    (5.773 : ℝ) < 5 / Real.sqrt 0.75 ∧ 5 / Real.sqrt 0.75 < (5.774 : ℝ) := by
  have s1 : (0.86602 : ℝ) < Real.sqrt 0.75 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have s2 : Real.sqrt 0.75 < 0.86603 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs : (0 : ℝ) < Real.sqrt 0.75 := by linarith
  constructor
  · rw [lt_div_iff₀ hs]; linarith
  · rw [div_lt_iff₀ hs]; linarith

/-- ε of the wire array and μ of the ring array at frequency f (GHz). -/
def epsW (f : ℝ) : ℝ := 1 - (9.11 / f) ^ 2
def muR (f : ℝ) : ℝ := 1 - 0.25 * f ^ 2 / (f ^ 2 - 5 ^ 2)

theorem double_negative_example :
    -1.85 < epsW 5.4 ∧ epsW 5.4 < -1.84 ∧ -0.753 < muR 5.4 ∧ muR 5.4 < -0.752 ∧
      1.17 ^ 2 < epsW 5.4 * muR 5.4 ∧ epsW 5.4 * muR 5.4 < 1.18 ^ 2 := by
  unfold epsW muR
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- The inner mass obeys −mω²x = −κ(x − X) with κ = mω₀². -/
theorem effective_mass (m w w0 X : ℝ) (h : w0 ^ 2 - w ^ 2 ≠ 0) :
    -(m * w ^ 2 * (X * w0 ^ 2 / (w0 ^ 2 - w ^ 2)))
      = -(m * w0 ^ 2 * (X * w0 ^ 2 / (w0 ^ 2 - w ^ 2) - X)) := by
  have e : X * w0 ^ 2 / (w0 ^ 2 - w ^ 2) - X = X * w ^ 2 / (w0 ^ 2 - w ^ 2) := by
    rw [eq_div_iff h, sub_mul, div_mul_cancel₀ _ h]; ring
  rw [e]; ring

theorem effective_mass_example : 1 + 1 / (1 - (1.2 : ℝ) ^ 2) = -(14 / 11) := by norm_num

theorem metasurface_example : (1 : ℝ) / 2 = 0.5 ∧ Real.sin (Real.pi / 6) = 1 / 2 := by
  exact ⟨by norm_num, Real.sin_pi_div_six⟩

theorem snell_example : (1 / 2 : ℝ) / (-1.5) = -(1 / 3) := by norm_num

end

end WikiPhysics.Metamaterial
