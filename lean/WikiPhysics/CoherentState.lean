import Mathlib

/-!
# Coherent state (מצב קוהרנטי)

**No experimental axiom.** The article's numbers follow from the definition of the coherent
state and from exact SI constants; it quotes no measured value that the theory must reproduce.

Checked:
* `poisson_ratio`: `P(n+1)·(n+1) = |α|²·P(n)` for `P(n) = e^{-|α|²}|α|^{2n}/n!`, and
  `p3_eq_p4`: `4³/3! = 4⁴/4!`.
* `exp_neg_four_bounds`: `0.018315 < e^{-4} < 0.018316`, and `p3_bounds`:
  `0.1953 < e^{-4}·4³/3! < 0.1954`.
* `quadrature_variance`: with `α = u + iv`,
  `⟨(a + a†)²⟩ − ⟨a + a†⟩² = (2(u² − v²) + 2(u² + v²) + 1) − (2u)² = 1`.
* `overlap_exponent`: `−|α|² − |β|² + 2 Re(α* β) = −|α − β|²` in real coordinates.
* `fock_g2`: `n(n − 1)/n² = 1 − 1/n`.
* `laser_photons`: a 1 mW, 633 nm beam carries between 3.18e9 and 3.19e9 photons per μs,
  and `rel_fluct`: `N·(1.77e-5)² < 1 < N·(1.78e-5)²`, so `1/√N` lies between those numbers.

Not checked: the completeness relation, the BCH factorisation of the displacement operator,
the Gaussian wave function and the figure.
-/

namespace WikiPhysics.CoherentState

noncomputable section

/-- Poisson weights with mean `m = |α|²`. -/
def P (m : ℝ) (n : ℕ) : ℝ := Real.exp (-m) * m ^ n / (n.factorial : ℝ)

theorem poisson_ratio (m : ℝ) (n : ℕ) : P m (n + 1) * ((n : ℝ) + 1) = m * P m n := by
  unfold P
  rw [Nat.factorial_succ]
  have h : ((n.factorial : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have h' : ((n : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  first | (field_simp; ring) | field_simp

theorem p3_eq_p4 : (4 : ℝ) ^ 3 / 6 = (4 : ℝ) ^ 4 / 24 := by norm_num

theorem exp_neg_four_bounds :
    (0.018315 : ℝ) < Real.exp (-4) ∧ Real.exp (-4) < (0.018316 : ℝ) := by
  have hl := Real.exp_one_gt_d9
  have hu := Real.exp_one_lt_d9
  have h0 : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have e2l : (7.38905 : ℝ) < Real.exp 1 * Real.exp 1 := by nlinarith
  have e2u : Real.exp 1 * Real.exp 1 < (7.38906 : ℝ) := by nlinarith
  have e4l : (54.5980 : ℝ) < (Real.exp 1 * Real.exp 1) * (Real.exp 1 * Real.exp 1) := by
    nlinarith [mul_pos h0 h0]
  have e4u : (Real.exp 1 * Real.exp 1) * (Real.exp 1 * Real.exp 1) < (54.5983 : ℝ) := by
    nlinarith [mul_pos h0 h0]
  have h4 : Real.exp (-4) * ((Real.exp 1 * Real.exp 1) * (Real.exp 1 * Real.exp 1)) = 1 := by
    simp only [← Real.exp_add]; norm_num
  generalize Real.exp (-4) = y at h4 ⊢
  generalize (Real.exp 1 * Real.exp 1) * (Real.exp 1 * Real.exp 1) = z at h4 e4l e4u
  constructor <;> nlinarith

theorem p3_bounds :
    (0.1953 : ℝ) < Real.exp (-4) * 4 ^ 3 / 6 ∧ Real.exp (-4) * 4 ^ 3 / 6 < (0.1954 : ℝ) := by
  obtain ⟨h1, h2⟩ := exp_neg_four_bounds
  constructor <;> linarith

theorem quadrature_variance (u v : ℝ) :
    (2 * (u ^ 2 - v ^ 2) + 2 * (u ^ 2 + v ^ 2) + 1) - (2 * u) ^ 2 = 1 := by ring

theorem overlap_exponent (a b c d : ℝ) :
    -(a ^ 2 + b ^ 2) - (c ^ 2 + d ^ 2) + 2 * (a * c + b * d)
      = -((a - c) ^ 2 + (b - d) ^ 2) := by ring

theorem fock_g2 (n : ℝ) (h : n ≠ 0) : n * (n - 1) / n ^ 2 = 1 - 1 / n := by
  first | (field_simp; ring) | field_simp

/-- Photons per microsecond in a 1 mW beam at 633 nm (exact `h`, `c`). -/
def Nph : ℝ := 1e-3 * 1e-6 / (6.62607015e-34 * 299792458 / 633e-9)

theorem laser_photons : (3.18e9 : ℝ) < Nph ∧ Nph < (3.19e9 : ℝ) := by
  unfold Nph; constructor <;> norm_num

theorem rel_fluct : Nph * (1.77e-5 : ℝ) ^ 2 < 1 ∧ 1 < Nph * (1.78e-5 : ℝ) ^ 2 := by
  unfold Nph; constructor <;> norm_num

end

end WikiPhysics.CoherentState
