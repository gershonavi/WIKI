import WikiPhysics.Basic

/-!
# Coulomb's law — חוק קולון

* Measured value (axiom, published bar, Williams, Faller & Hill 1971): writing the exponent as 2 + q,
  q = (2.7 ± 3.1) × 10⁻¹⁶. `inverse_square_within_error_bar`: q = 0 lies in the bar.
  `robison_outside_error_bar`: Robison's 1769 exponent 2.06 (q = 0.06) does not.
* `coulomb_1785`: halving the distance (36 → 18) multiplies the predicted twist by exactly 4, as in the reading 144;
  at 8.5 the prediction is between 645 and 646, against the reading 575.5, which is 10–12% lower.
* `three_charges`: the force on q₃ (components and size). `balance`: the zero-force point at 2d/3.
* `dipole`: the exact axial field. `flux`: E·4πr² does not depend on r. `line_charge`: ∫cos = 2.
* `shell_pair`: in the narrow double cone the two forces are equal. `atom_ratio`: e²k/(G m_e m_p).
* k = 8.9875517873 × 10⁹ and G, m_e, m_p enter as numbers.
* Not proved: Gauss's law for a general surface, the quantum derivation.
-/

namespace WikiPhysics.CoulombLaw

noncomputable section

def k : ℝ := 8.9875517873e9

axiom q1971 : ℝ
axiom q1971_bar : (2.7e-16 : ℝ) - 3.1e-16 ≤ q1971 ∧ q1971 ≤ (2.7e-16 : ℝ) + 3.1e-16

theorem inverse_square_within_error_bar :
    (2.7e-16 : ℝ) - 3.1e-16 ≤ 0 ∧ (0 : ℝ) ≤ (2.7e-16 : ℝ) + 3.1e-16 := by constructor <;> norm_num

theorem robison_outside_error_bar : (2.7e-16 : ℝ) + 3.1e-16 < 0.06 := by norm_num

theorem coulomb_1785 : (36 : ℝ) * (36 / 18) ^ 2 = 144 ∧ (645 : ℝ) < 36 * (36 / 8.5) ^ 2 ∧
    36 * (36 / 8.5) ^ 2 < (646 : ℝ) ∧ (0.88 : ℝ) < 575.5 / 646 ∧ 575.5 / 645 < (0.9 : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

theorem three_charges :
    (11.23 : ℝ) < k * 2e-12 / 0.04 ^ 2 ∧ k * 2e-12 / 0.04 ^ 2 < 11.24 ∧
    (3.59 : ℝ) < k * 1e-12 / 0.05 ^ 2 ∧ k * 1e-12 / 0.05 ^ 2 < 3.60 ∧
    (8.63 : ℝ) ^ 2 < (k * 1e-12 / 0.05 ^ 2 * (3 / 5)) ^ 2 +
      (k * 2e-12 / 0.04 ^ 2 - k * 1e-12 / 0.05 ^ 2 * (4 / 5)) ^ 2 ∧
    (k * 1e-12 / 0.05 ^ 2 * (3 / 5)) ^ 2 +
      (k * 2e-12 / 0.04 ^ 2 - k * 1e-12 / 0.05 ^ 2 * (4 / 5)) ^ 2 < (8.64 : ℝ) ^ 2 := by
  unfold k; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

theorem balance (d : ℝ) (hd : d ≠ 0) : 4 / (2 / 3 * d) ^ 2 = 1 / (d - 2 / 3 * d) ^ 2 := by
  have e : d - 2 / 3 * d = 1 / 3 * d := by ring
  rw [e, mul_pow, mul_pow, div_eq_div_iff (by positivity) (by positivity)]; ring

theorem dipole (r a : ℝ) (h1 : r - a ≠ 0) (h2 : r + a ≠ 0) :
    1 / (r - a) ^ 2 - 1 / (r + a) ^ 2 = 4 * r * a / ((r - a) * (r + a)) ^ 2 := by
  rw [div_sub_div _ _ (pow_ne_zero 2 h1) (pow_ne_zero 2 h2), mul_pow]; congr 1; ring

theorem flux (q r : ℝ) (hr : r ≠ 0) : k * q / r ^ 2 * (4 * Real.pi * r ^ 2) = 4 * Real.pi * k * q := by
  first | (field_simp; ring) | field_simp

theorem line_charge : (∫ x in (-(Real.pi / 2))..(Real.pi / 2), Real.cos x) = 2 := by
  rw [integral_cos, Real.sin_neg, Real.sin_pi_div_two]; norm_num

theorem shell_pair (s w r1 r2 : ℝ) (h1 : r1 ≠ 0) (h2 : r2 ≠ 0) :
    s * (w * r1 ^ 2) / r1 ^ 2 = s * (w * r2 ^ 2) / r2 ^ 2 := by
  rw [← mul_assoc, ← mul_assoc, mul_div_assoc, mul_div_assoc, div_self (pow_ne_zero 2 h1),
    div_self (pow_ne_zero 2 h2)]

theorem atom_ratio : (2.26e39 : ℝ) < k * e ^ 2 / (6.6743e-11 * 9.10938e-31 * 1.672622e-27) ∧
    k * e ^ 2 / (6.6743e-11 * 9.10938e-31 * 1.672622e-27) < (2.28e39 : ℝ) := by
  unfold k e; constructor <;> norm_num

end

end WikiPhysics.CoulombLaw
