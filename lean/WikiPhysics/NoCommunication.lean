import WikiPhysics.Basic

/-!
# The no-communication theorem (משפט אי-התקשורת)

* `no_communication`: for Kraus matrices `V k` with `∑ V† V = 1` acting on Alice's index, Bob's reduced matrix is unchanged.
  Finite dimensions, any finite number of outcomes; written in components.
* `singlet_marginal`, `two_ensembles`: the two worked examples; `ten_copies`: 2·2⁻¹⁰ < 0.2 %.
* `box_no_signal`, `box_chsh`: the Popescu–Rohrlich box has uniform marginals and reaches S = 4.

Data (axioms):
* `S`, the Delft experiment 2015, 2.42 ± 0.20 (published standard error): `local_bound_outside_error_bar`, S > 2 in the bar;
* `d`, the largest of the four signalling differences in arXiv:1606.00784, 0.086 with standard error 0.040;
  the bar used is three standard errors, **our** choice: `zero_within_error_bar`.

Not checked: the version of quantum field theory, the statistics of the experiment.
-/

namespace WikiPhysics.NoCommunication

noncomputable section

open Real

theorem no_communication {a b κ : Type*} [Fintype a] [Fintype κ] [DecidableEq a]
    (V : κ → a → a → ℂ) (ρ : a → b → a → b → ℂ)
    (h : ∀ p q, ∑ k, ∑ x, star (V k x q) * V k x p = if p = q then 1 else 0) (i j : b) :
    ∑ k, ∑ x, ∑ p, ∑ q, V k x p * ρ p i q j * star (V k x q) = ∑ p, ρ p i p j := by
  have s1 : ∀ k, ∑ x, ∑ p, ∑ q, V k x p * ρ p i q j * star (V k x q)
      = ∑ p, ∑ q, ∑ x, V k x p * ρ p i q j * star (V k x q) := by
    intro k
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    exact Finset.sum_comm
  have s2 : ∀ p q, ∑ k, ∑ x, V k x p * ρ p i q j * star (V k x q)
      = ρ p i q j * (if p = q then 1 else 0) := by
    intro p q
    rw [← h p q, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  calc ∑ k, ∑ x, ∑ p, ∑ q, V k x p * ρ p i q j * star (V k x q)
      = ∑ k, ∑ p, ∑ q, ∑ x, V k x p * ρ p i q j * star (V k x q) :=
        Finset.sum_congr rfl fun k _ => s1 k
    _ = ∑ p, ∑ k, ∑ q, ∑ x, V k x p * ρ p i q j * star (V k x q) := Finset.sum_comm
    _ = ∑ p, ∑ q, ∑ k, ∑ x, V k x p * ρ p i q j * star (V k x q) :=
        Finset.sum_congr rfl fun p _ => Finset.sum_comm
    _ = ∑ p, ∑ q, ρ p i q j * (if p = q then 1 else 0) :=
        Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => s2 p q
    _ = ∑ p, ρ p i p j := by simp

theorem singlet_marginal (t : ℝ) : 1 / 2 * sin (t / 2) ^ 2 + 1 / 2 * cos (t / 2) ^ 2 = 1 / 2 := by
  have := sin_sq_add_cos_sq (t / 2)
  linarith

theorem two_ensembles : (0.8 : ℝ) • !![(1 : ℝ), 0; 0, 0] + (0.2 : ℝ) • !![(0 : ℝ), 0; 0, 1]
    = (0.5 : ℝ) • !![(0.8 : ℝ), 0.4; 0.4, 0.2] + (0.5 : ℝ) • !![(0.8 : ℝ), -0.4; -0.4, 0.2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

theorem ten_copies : (2 * (1 / 2) ^ 10 : ℝ) < 0.002 := by norm_num

/-- Popescu–Rohrlich box: probability 1/2 when `a + b = x y` in ℤ/2 -/
def box (a b x y : ZMod 2) : ℚ := if a + b = x * y then 1 / 2 else 0

theorem box_no_signal : ∀ b x x' y : ZMod 2,
    box 0 b x y + box 1 b x y = box 0 b x' y + box 1 b x' y := by
  unfold box; decide +kernel

/-- correlation of the outcomes ±1 -/
def corr (x y : ZMod 2) : ℚ := box 0 0 x y + box 1 1 x y - box 0 1 x y - box 1 0 x y

theorem box_chsh : corr 0 0 + corr 0 1 + corr 1 0 - corr 1 1 = 4 := by
  unfold corr box; decide +kernel

axiom S : ℝ
axiom S_bar : (pm 2.42 0.20).mem S

theorem local_bound_outside_error_bar : 2 < S := by
  have h : (2.42 : ℝ) - 0.20 ≤ S := S_bar.1
  norm_num at h
  linarith

axiom d : ℝ
axiom d_bar : (pm 0.086 (3 * 0.040)).mem d

theorem zero_within_error_bar : (pm 0.086 (3 * 0.040)).mem 0 := by
  constructor
  · show (0.086 : ℝ) - 3 * 0.040 ≤ 0
    norm_num
  · show (0 : ℝ) ≤ 0.086 + 3 * 0.040
    norm_num

end

end WikiPhysics.NoCommunication
