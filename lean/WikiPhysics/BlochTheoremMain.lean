import WikiPhysics.Basic

/-!
# Bloch's theorem — משפט בלוך

**Experimental axiom** (published uncertainty): Bloch frequency of ⁸⁸Sr atoms in a vertical 532 nm lattice, 574.568(3) Hz (Ferrari et al., PRL 97 (2006)
060402). The lattice wavelength is quoted as 532 nm; the bar ± 0.5 nm (rounding) is **ours**.
* `gravity_within_error_bar`: g = 2hν/(mλ) lies in 9.805 ± 0.011 m/s², which contains the local value 9.8049 (quoted).

Theory: `bloch_form`: if ψ(x + a) = e^{ika}ψ(x), then u = e^{−ikx}ψ has period a; `ring_wave`, `ring_four`: the ring of atoms, E = −t(λ + 1/λ);
`kronig_penney`: elimination of the two matching conditions; `wannier_four`, `full_band`, `effective_mass`; `gap`: eigenvalues ε ± V; `bands`: numbers for the example.
**Not checked:** simultaneous diagonalisation in the infinite crystal, |λ| = 1, the semiclassical equation of motion.
-/

namespace WikiPhysics.BlochTheoremMain

noncomputable section

axiom nuB : ℝ
/-- Hz -/
axiom nuB_bar : (pm 574.568 0.003).mem nuB
axiom lamL : ℝ
/-- nm; rounding bar, ours -/
axiom lamL_bar : (pm 532 0.5).mem lamL

def mSr : ℝ := 87.9056 * 1.66053907e-27

def g : ℝ := 2 * h * nuB / (mSr * (lamL * 1e-9))

theorem gravity_within_error_bar : (pm 9.805 0.011).mem g := by
  have a1 : (574.568 : ℝ) - 0.003 ≤ nuB := nuB_bar.1
  have a2 : nuB ≤ (574.568 : ℝ) + 0.003 := nuB_bar.2
  have b1 : (532 : ℝ) - 0.5 ≤ lamL := lamL_bar.1
  have b2 : lamL ≤ (532 : ℝ) + 0.5 := lamL_bar.2
  have hl : 0 < lamL := by linarith
  have hm : 0 < mSr * (lamL * 1e-9) := by unfold mSr; positivity
  unfold g
  constructor
  · show (9.805 : ℝ) - 0.011 ≤ _
    rw [le_div_iff₀ hm]; unfold mSr h; norm_num at a1 b2 ⊢; linarith
  · show _ ≤ (9.805 : ℝ) + 0.011
    rw [div_le_iff₀ hm]; unfold mSr h; norm_num at a2 b1 ⊢; linarith

theorem bloch_form (ψ : ℝ → ℂ) (k a : ℝ) (hψ : ∀ x, ψ (x + a) = Complex.exp (Complex.I * k * a) * ψ x) (x : ℝ) :
    Complex.exp (-(Complex.I * k * ((x + a : ℝ) : ℂ))) * ψ (x + a) = Complex.exp (-(Complex.I * k * (x : ℂ))) * ψ x := by
  rw [hψ, ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast; ring

/-- c_j = z^j solves the hopping equation with E = −t(z + 1/z) -/
theorem ring_wave (t z : ℂ) (hz : z ≠ 0) (j : ℕ) : -t * (z ^ j + z ^ (j + 2)) = (-t * (z + z⁻¹)) * z ^ (j + 1) := by
  field_simp
  ring

theorem ring_four : (Complex.I) ^ 4 = 1 ∧ (-1 : ℂ) ^ 4 = 1 ∧ Complex.I + Complex.I⁻¹ = 0 := by
  refine ⟨Complex.I_pow_four, by norm_num, ?_⟩
  rw [Complex.inv_I]; ring

/-- matching conditions at the barrier; z = e^{ika}, C = cos qa, S = sin qa, w = P/(qa) -/
theorem kronig_penney (A B C S w z : ℂ) (hA : A ≠ 0) (hz : z ≠ 0) (hS : S ≠ 0) (h1 : C ^ 2 + S ^ 2 = 1)
    (cont : A * C + B * S = z * A) (jump : z * B - (-A * S + B * C) = 2 * w * z * A) : (z + z⁻¹) / 2 = C + w * S := by
  have h2 : A * (z ^ 2 + 1 - 2 * z * C - 2 * w * z * S) = 0 := by
    linear_combination S * jump - (z - C) * cont - A * h1
  have h3 : z ^ 2 + 1 - 2 * z * C - 2 * w * z * S = 0 := by
    rcases mul_eq_zero.mp h2 with h | h
    · exact absurd h hA
    · exact h
  have h4 : z * z⁻¹ = 1 := mul_inv_cancel₀ hz
  have h5 : z * (z + z⁻¹ - 2 * (C + w * S)) = 0 := by linear_combination h3 + h4
  rcases mul_eq_zero.mp h5 with h | h
  · exact absurd h hz
  · linear_combination h / 2

/-- the four Bloch states of the ring add up to one atom -/
theorem wannier_four : ((1 : ℂ) + 1 + 1 + 1) / 4 = 1 ∧ ((1 : ℂ) + Complex.I + (-1) + (-Complex.I)) / 4 = 0 ∧
    ((1 : ℂ) + (-1) + 1 + (-1)) / 4 = 0 := by
  refine ⟨by norm_num, by ring, by norm_num⟩

/-- a full band carries no current: ∫ dE/dk over a period for E = −2t cos k -/
theorem full_band (t : ℝ) : ∫ k in (-Real.pi)..Real.pi, 2 * t * Real.sin k = 0 := by
  rw [intervalIntegral.integral_const_mul, integral_sin]; simp

theorem effective_mass : |(1.054572e-34) ^ 2 / (2 * 1.602177e-19 * (3e-10) ^ 2) / 9.10938e-31 - (0.4233 : ℝ)| < 0.0005 := by
  rw [abs_lt]; constructor <;> norm_num

theorem gap (e' V : ℝ) : (e' - (e' + V)) ^ 2 - V ^ 2 = 0 ∧ (e' - (e' - V)) ^ 2 - V ^ 2 = 0 := by constructor <;> ring

theorem bands : |0.71636 ^ 2 * 4.1787 - (2.144 : ℝ)| < 0.001 ∧ |1.5 ^ 2 * 4.1787 - (9.402 : ℝ)| < 0.001 ∧ |2 ^ 2 * 4.1787 - (16.715 : ℝ)| < 0.001 := by
  refine ⟨?_, ?_, ?_⟩ <;> (rw [abs_lt]; constructor <;> norm_num)

end

end WikiPhysics.BlochTheoremMain
