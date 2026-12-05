import WikiPhysics.Basic

/-!
# Ensemble interpretation

Checks for the Hebrew article "פרשנות האנסמבל":

* the quantum die: six amplitudes `1/√6` give probabilities `1/6` that sum to 1;
* a global phase does not change any Born probability;
* superposition vs mixture: `|a + b|² = |a|² + |b|² + 2 Re(a b̄)`; the mixture lacks the cross term;
* purity `tr ρ²`: 1 for a pure state, 1/2 for an equal mixture of two orthogonal states;
* the frequentist reading: the standard deviation of an observed frequency is `√(p(1-p)/n)`;
  for a die after 10 000 throws it is ≈ 0.0037;
* Duane's rule: momentum transfer in quanta `h/d` is the grating equation `d sin θ = n λ`;
* the quantum Zeno effect (Itano et al. 1990): after `N` equally spaced measurements during a
  π pulse the transition probability is `(1 - cos^N(π/N))/2`, equal to 1, 1/2, 3/8 for N = 1, 2, 4
  and at most `π²/(4N)` for N ≥ 3.
-/

namespace WikiPhysics.EnsembleInterpretation

open WikiPhysics

/-! ## Born rule for the quantum die -/

theorem die_prob : (1 / Real.sqrt 6) ^ 2 = 1 / 6 := by
  rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num

theorem die_total : 6 * (1 / Real.sqrt 6) ^ 2 = 1 := by
  rw [die_prob]; norm_num

/-- Multiplying an amplitude by a phase `e^{iφ}` leaves `|a|²` unchanged. -/
theorem phase_invariance (φ : ℝ) (a : ℂ) :
    ‖Complex.exp (φ * Complex.I) * a‖ ^ 2 = ‖a‖ ^ 2 := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-! ## Superposition and mixture -/

/-- The interference (cross) term. -/
theorem cross_term (a b : ℂ) :
    Complex.normSq (a + b) = Complex.normSq a + Complex.normSq b + 2 * (a * (starRingEnd ℂ) b).re := by
  rw [Complex.normSq_add]

/-- With real amplitudes of opposite sign the superposition gives zero where the mixture gives
`a² + b²` (a dark fringe). -/
theorem dark_fringe (a : ℝ) : (a + -a) ^ 2 = 0 ∧ a ^ 2 + (-a) ^ 2 = 2 * a ^ 2 := by
  constructor <;> ring

/-- Purity `tr ρ²` of a 2×2 density matrix `[[p, c], [c̄, 1-p]]` with real `c`:
`p² + (1-p)² + 2c²`. -/
def purity (p c : ℝ) : ℝ := p ^ 2 + (1 - p) ^ 2 + 2 * c ^ 2

/-- The pure state `(|1⟩+|2⟩)/√2`: `p = 1/2`, `c = 1/2`. -/
theorem purity_pure : purity (1 / 2) (1 / 2) = 1 := by norm_num [purity]

/-- The 50/50 mixture of `|1⟩` and `|2⟩`: `p = 1/2`, `c = 0`. -/
theorem purity_mixture : purity (1 / 2) 0 = 1 / 2 := by norm_num [purity]

/-- In general the purity of a qubit with real coherence is at most 1 exactly when
`c² ≤ p(1-p)` (positivity of ρ), with equality for pure states. -/
theorem purity_le_one (p c : ℝ) (h : c ^ 2 ≤ p * (1 - p)) : purity p c ≤ 1 := by
  unfold purity; nlinarith

/-! ## Frequencies -/

/-- One sixth: variance of the frequency after `n` throws is `p(1-p)/n = 5/(36 n)`. -/
theorem die_variance : (1 / 6 : ℝ) * (1 - 1 / 6) = 5 / 36 := by norm_num

/-- After 10 000 throws the standard deviation of the observed frequency of a face is ≈ 0.0037. -/
theorem die_sd : (0.0037 : ℝ) < Real.sqrt (5 / 36 / 10000) ∧
    Real.sqrt (5 / 36 / 10000) < (0.0038 : ℝ) := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-! ## Duane's momentum-transfer rule -/

/-- If the transverse momentum changes by `n h / d` and `λ = h/p`, then `d sin θ = n λ`. -/
theorem duane (p d h n s : ℝ) (hp : p ≠ 0) (hd : d ≠ 0) (hs : p * s = n * h / d) :
    d * s = n * (h / p) := by
  field_simp
  field_simp at hs
  linarith

/-! ## Quantum Zeno effect -/

/-- Transition probability after `N` measurements during a π pulse. -/
noncomputable def zeno (N : ℕ) : ℝ := (1 - Real.cos (Real.pi / N) ^ N) / 2

theorem zeno_one : zeno 1 = 1 := by
  simp [zeno]; norm_num

theorem zeno_two : zeno 2 = 1 / 2 := by
  simp [zeno, Real.cos_pi_div_two]

theorem zeno_four : zeno 4 = 3 / 8 := by
  unfold zeno
  have : Real.cos (Real.pi / (4 : ℕ)) ^ 4 = 1 / 4 := by
    have h4 : ((4 : ℕ) : ℝ) = 4 := by norm_num
    rw [h4, Real.cos_pi_div_four]
    have : (Real.sqrt 2 / 2) ^ 4 = ((Real.sqrt 2) ^ 2) ^ 2 / 16 := by ring
    rw [this, Real.sq_sqrt (by norm_num)]; norm_num
  rw [this]; norm_num

/-- For `N ≥ 3`, `zeno N ≤ π²/(4N)`: the transition is frozen as `N → ∞`. -/
theorem zeno_bound (N : ℕ) (hN : 3 ≤ N) : zeno N ≤ Real.pi ^ 2 / (4 * N) := by
  unfold zeno
  have hNr : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  set x := Real.pi / N with hx
  have hpi := Real.pi_lt_d2
  have hpi0 := Real.pi_pos
  have hx2 : x ^ 2 / 2 ≤ 1 := by
    have : x ≤ 3.15 / 3 := by
      rw [hx, div_le_div_iff₀ hNpos (by norm_num)]; nlinarith
    have hx0 : 0 ≤ x := by positivity
    nlinarith
  have hcos : 1 - x ^ 2 / 2 ≤ Real.cos x := Real.one_sub_sq_div_two_le_cos
  have h0 : 0 ≤ 1 - x ^ 2 / 2 := by linarith
  have hpow : (1 - x ^ 2 / 2) ^ N ≤ Real.cos x ^ N := pow_le_pow_left₀ h0 hcos N
  have hbern : 1 + (N : ℝ) * (-(x ^ 2 / 2)) ≤ (1 + -(x ^ 2 / 2)) ^ N :=
    one_add_mul_le_pow (by linarith) N
  have hNx : (N : ℝ) * x ^ 2 = Real.pi ^ 2 / N := by
    rw [hx]; field_simp
  have key : 1 - Real.cos x ^ N ≤ Real.pi ^ 2 / (2 * N) := by
    have : (1 + -(x ^ 2 / 2)) = 1 - x ^ 2 / 2 := by ring
    rw [this] at hbern
    have e2 : Real.pi ^ 2 / (2 * N) = (N : ℝ) * x ^ 2 / 2 := by
      rw [hNx]; field_simp
    rw [e2]; nlinarith
  have e4 : Real.pi ^ 2 / (4 * N) = Real.pi ^ 2 / (2 * N) / 2 := by
    field_simp; ring
  rw [e4]; linarith

end WikiPhysics.EnsembleInterpretation
