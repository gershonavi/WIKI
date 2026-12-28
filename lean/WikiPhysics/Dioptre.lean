import WikiPhysics.Basic

/-!
# Dioptre — דיופטר

* `powers_add`: two thin lenses in contact; `separated_lenses`: P₁ + P₂ − d P₁P₂.
* `single_surface`: refraction at a sphere for small angles gives focal distance n₂R/(n₂ − n₁).
* `vertex_distance`: 1/(1/P − d) = P/(1 − dP); numbers of the examples.

**Experimental axioms**: population means of 218 healthy adults (Zocher et al., BMC Ophthalmology 2016): power of the front surface of the cornea 47.62 ± 1.59 D and of the
back surface −6.03 ± 0.24 D (horizontal meridian). The published ± is the STANDARD DEVIATION BETWEEN PEOPLE, not an uncertainty of the mean, so "within the bar" means: within
one standard deviation of the population. `front_within_error_bar`, `back_within_error_bar`: the model eye (radii 7.7 and 6.8 mm, indices 1.376 and 1.336, Gullstrand,
textbook values) lies there.

**Not checked:** thick-lens corrections, the age curve of accommodation, the total power of the eye.
-/

namespace WikiPhysics.Dioptre

noncomputable section

theorem powers_add (u v v1 P1 P2 : ℝ) (h1 : 1 / u + 1 / v1 = P1) (h2 : -(1 / v1) + 1 / v = P2) : 1 / u + 1 / v = P1 + P2 := by
  linarith

theorem separated_lenses (h P1 P2 d : ℝ) (hh : h ≠ 0) :
    (h * P1 + h * (1 - d * P1) * P2) / h = P1 + P2 - d * P1 * P2 := by
  rw [div_eq_iff hh]; ring

theorem single_surface (y R n1 n2 a b : ℝ) (hy : y ≠ 0) (hR : R ≠ 0) (hn : n2 ≠ 0) (hd : n2 - n1 ≠ 0) (ha : a = y / R)
    (snell : n1 * a = n2 * b) : y / (a - b) = n2 * R / (n2 - n1) := by
  have hb : b = n1 * a / n2 := by rw [eq_div_iff hn]; linarith
  have e : a - b = y * (n2 - n1) / (R * n2) := by
    rw [hb, ha]
    first | (field_simp; done) | (field_simp; ring1)
  rw [e]
  first | (field_simp; done) | (field_simp; ring1)

theorem vertex_distance (P d : ℝ) (hP : P ≠ 0) (h : 1 - d * P ≠ 0) : 1 / (1 / P - d) = P / (1 - d * P) := by
  have e : 1 / P - d = (1 - d * P) / P := by
    first | (field_simp; done) | (field_simp; ring1)
  rw [e, one_div_div]

theorem vertex_numbers : |(-10 : ℝ) / (1 - 0.012 * (-10)) - (-8.93)| < 0.002 ∧ |(-3 : ℝ) / (1 - 0.012 * (-3)) - (-2.90)| < 0.005 := by
  constructor <;> (rw [abs_lt]; constructor <;> norm_num)

theorem lens_examples : (0.5 * (10 + 5) : ℚ) = 7.5 ∧ (0.5 * (10 - 5) : ℚ) = 2.5 ∧ (5 + 5 - 0.1 * 5 * 5 : ℚ) = 7.5 ∧ (-1 / 0.5 + 6 : ℚ) = 4 := by norm_num

axiom P_front : ℝ
/-- mean ± standard deviation of the population, D -/
axiom P_front_bar : (pm 47.62 1.59).mem P_front
axiom P_back : ℝ
axiom P_back_bar : (pm (-6.03) 0.24).mem P_back

theorem front_within_error_bar : (pm 47.62 1.59).mem ((1.376 - 1) / 0.0077) := by constructor <;> norm_num

theorem back_within_error_bar : (pm (-6.03) 0.24).mem ((1.336 - 1.376) / 0.0068) := by constructor <;> norm_num

/-- under water the front surface keeps less than an eighth of its power -/
theorem under_water : (1.376 - 1.333) / 0.0077 < P_front / 8 := by
  obtain ⟨a, _⟩ := P_front_bar
  have a' : (46.03 : ℝ) ≤ P_front := le_trans (by norm_num) a
  have : ((1.376 - 1.333) / 0.0077 : ℝ) < 5.6 := by norm_num
  linarith

end

end WikiPhysics.Dioptre
