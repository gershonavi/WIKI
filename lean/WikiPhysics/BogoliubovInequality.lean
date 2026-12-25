import WikiPhysics.Basic

/-!
# Bogoliubov inequality (אי-שוויון בוגוליובוב)

**No experimental axiom**: a theorem of quantum statistical mechanics; the
scalar ingredients of its proof and of the spin-½ example are checked.

* `weight_positive`: for `β > 0` and `E_n ≠ E_m`,
  `(e^{−βE_m} − e^{−βE_n})/(E_n − E_m) > 0` — the Bogoliubov product is
  positive semi-definite;
* `tanh_bound_large`: for `x ≥ 1`, `e^{2x} − 1 ≤ x (e^{2x} + 1)`, i.e. `tanh x ≤ x`
  (the step `(A,A) ≤ (β/2)⟨{A,A†}⟩`; the region `x < 1` is the standard
  series argument, not formalised here);
* `tanh_bound_half`: the instance `x = 1/2`: `e − 1 ≤ (e + 1)/2`;
* `pauli_double_commutator`: `(−2 i h)(2 i) = 4h` in `ℂ`;
* `spin_example`: the inequality `(β/2)·2·4h·t ≥ 4t²` is equivalent (for
  `t > 0`) to `βh ≥ t`.
-/

namespace WikiPhysics.BogoliubovInequality

theorem weight_positive (β En Em : ℝ) (hβ : 0 < β) (hne : En ≠ Em) :
    0 < (Real.exp (-β * Em) - Real.exp (-β * En)) / (En - Em) := by
  rcases lt_or_gt_of_ne hne with h | h
  · apply div_pos_of_neg_of_neg
    · have : -β * Em < -β * En := by nlinarith
      linarith [Real.exp_lt_exp.mpr this]
    · linarith
  · apply div_pos
    · have : -β * En < -β * Em := by nlinarith
      linarith [Real.exp_lt_exp.mpr this]
    · linarith

theorem tanh_bound_large (x : ℝ) (hx : 1 ≤ x) :
    Real.exp (2 * x) - 1 ≤ x * (Real.exp (2 * x) + 1) := by
  have he := Real.exp_pos (2 * x)
  nlinarith

theorem tanh_bound_half : Real.exp 1 - 1 ≤ (Real.exp 1 + 1) / 2 := by
  have := Real.exp_one_lt_d9; linarith

theorem pauli_double_commutator (h : ℂ) : (-2 * Complex.I * h) * (2 * Complex.I) = 4 * h := by
  ring_nf; rw [Complex.I_sq]; ring

theorem spin_example (β h t : ℝ) (ht : 0 < t) :
    4 * t ^ 2 ≤ β / 2 * 2 * (4 * h * t) ↔ t ≤ β * h := by
  constructor
  · intro H; nlinarith
  · intro H; nlinarith

end WikiPhysics.BogoliubovInequality
