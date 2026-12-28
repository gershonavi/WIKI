import WikiPhysics.Basic

/-!
# Wick rotation (סיבוב ויק)

No experimental axiom: the article is about an identity between functions, not about a measured number.
The one empirical statement in it (lattice hadron masses agree with experiment) is quoted, not checked.

Proved:
* `metric`: `-(−iτ)² = τ²`; `phase_to_weight`: `exp(-iEt) = exp(-Eτ)` at `t = -iτ`;
* `action_sign`: the integrand of `iS` becomes minus the Euclidean Lagrangian;
* `partition_sum`: `∑ exp(-β(n+1/2)) = exp(-β/2)/(1-exp(-β))`;
* `free_energy_10`: at `β = 10` the correction `ln(1-e^{-10})` is between -0.0001 and 0;
* `euclid_antiderivative`, `euclid_integral`: the rotated propagator integral, `(1/2π) ∫ dk/(1+k²) = 1/2` (`E = 1`);
* `hanging_to_thrown`: the parabola of the hanging spring becomes that of the thrown stone;
* `hawking_period`: period `8πGM/c³` gives `kT = ħc³/(8πGM)`.

Not proved: the contour rotation itself (Cauchy's theorem), the Osterwalder–Schrader theorem.
-/

namespace WikiPhysics.WickRotation

noncomputable section

open Real

theorem metric (τ : ℂ) : -(-Complex.I * τ) ^ 2 = τ ^ 2 := by
  have : (-Complex.I * τ) ^ 2 = Complex.I ^ 2 * τ ^ 2 := by ring
  rw [this, Complex.I_sq]; ring

theorem phase_to_weight (E τ : ℂ) : Complex.exp (-Complex.I * E * (-Complex.I * τ)) = Complex.exp (-(E * τ)) := by
  congr 1
  have : -Complex.I * E * (-Complex.I * τ) = Complex.I ^ 2 * (E * τ) := by ring
  rw [this, Complex.I_sq]; ring

/-- `ẋ² = -x'²` and `dt = -i dτ`. -/
theorem action_sign (m x' V : ℂ) :
    Complex.I * (m / 2 * (-(x' ^ 2)) - V) * (-Complex.I) = -(m / 2 * x' ^ 2 + V) := by
  have : Complex.I * (m / 2 * (-(x' ^ 2)) - V) * (-Complex.I) = Complex.I ^ 2 * (m / 2 * x' ^ 2 + V) := by ring
  rw [this, Complex.I_sq]; ring

theorem partition_sum (β : ℝ) (hβ : 0 < β) :
    ∑' n : ℕ, exp (-β / 2) * exp (-β) ^ n = exp (-β / 2) / (1 - exp (-β)) := by
  have h1 : exp (-β) < 1 := by
    rw [Real.exp_lt_one_iff]; linarith
  rw [tsum_mul_left, tsum_geometric_of_lt_one (exp_pos _).le h1]
  exact (div_eq_mul_inv _ _).symm

theorem exp_ten : exp (-10 : ℝ) < (0.00005 : ℝ) := by
  have h := exp_one_gt_d9
  have h2 : (2.718 : ℝ) < exp 1 := by linarith
  have e : exp (10 : ℝ) = exp 1 ^ 10 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h3 : (2.718 : ℝ) ^ 10 < exp (10 : ℝ) := by
    rw [e]; gcongr
  have h4 : (20000 : ℝ) < exp (10 : ℝ) := lt_trans (by norm_num) h3
  rw [Real.exp_neg]
  have : (exp (10 : ℝ))⁻¹ < (20000 : ℝ)⁻¹ := by
    apply inv_strictAnti₀ (by norm_num) h4
  calc (exp (10 : ℝ))⁻¹ < (20000 : ℝ)⁻¹ := this
    _ = 0.00005 := by norm_num

theorem free_energy_10 : (-0.0001 : ℝ) < log (1 - exp (-10)) ∧ log (1 - exp (-10)) < 0 := by
  have h1 := exp_ten
  have h0 := exp_pos (-10 : ℝ)
  have hp : (0 : ℝ) < 1 - exp (-10) := by linarith [show (0.00005 : ℝ) < 1 by norm_num]
  constructor
  · -- log x ≥ 1 - 1/x
    have h := Real.one_sub_inv_le_log_of_pos hp
    have h2 : (1 - exp (-10 : ℝ))⁻¹ < (1.0001 : ℝ) := by
      rw [inv_lt_comm₀ hp (by norm_num)]
      have : (1.0001 : ℝ)⁻¹ < 0.99995 := by norm_num
      linarith
    linarith
  · apply Real.log_neg hp
    linarith

theorem euclid_antiderivative (E k : ℝ) (hE : 0 < E) :
    HasDerivAt (fun k => arctan (k / E) / E) (1 / (k ^ 2 + E ^ 2)) k := by
  have h0 : HasDerivAt (fun k : ℝ => k / E) (1 / E) k := (hasDerivAt_id k).div_const E
  have h := h0.arctan.div_const E
  convert h using 1
  have h1 : k ^ 2 + E ^ 2 ≠ 0 := by positivity
  have h2 : 1 + (k / E) ^ 2 ≠ 0 := by positivity
  field_simp
  ring

theorem euclid_integral : 1 / (2 * π) * ∫ k : ℝ, (1 + k ^ 2)⁻¹ = 1 / 2 := by
  rw [integral_univ_inv_one_add_sq]
  have := Real.pi_ne_zero
  field_simp

theorem hanging_to_thrown (g m t : ℂ) : g / (2 * m) * (Complex.I * t) ^ 2 = -(g / (2 * m)) * t ^ 2 := by
  rw [mul_pow, Complex.I_sq]; ring

theorem hawking_period (hbar G M c : ℝ) (hG : G ≠ 0) (hM : M ≠ 0) (hc : c ≠ 0) :
    hbar / (8 * π * G * M / c ^ 3) = hbar * c ^ 3 / (8 * π * G * M) := by
  have := Real.pi_ne_zero
  field_simp

end

end WikiPhysics.WickRotation
