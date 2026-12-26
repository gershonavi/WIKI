import WikiPhysics.Basic

/-!
# Auger recombination (רקומבינציית אוז'ה)

No experimental axiom. The Auger coefficients of silicon (Dziewior and Schmid 1977), the band
parameters of InSb and the illustrative ABC coefficients of a light-emitting diode are input
numbers.

Exact checks:
* detailed balance: the net rate `(C_n n + C_p p)(n p - n_i²)` vanishes in equilibrium;
* CHCC threshold (parabolic bands, one dimension of momentum suffices): if energy conservation
  at the optimal momentum split holds, `x (2m_e + m_h) = m_e (E_g (2m_e + m_h) + x)` with
  `x = ħ²K²/2`, then the initial kinetic energy `x/(2m_e + m_h)` equals `E_g m_e/(m_e + m_h)`;
* for InSb (`E_g = 0.17 eV`, `m_e = 0.014`, `m_h = 0.43`) that activation energy lies between
  5.3 and 5.4 meV;
* the minority lifetime `1/(C_n N_D²)` in n-Si with `N_D = 10¹⁹ cm⁻³` lies between 35 and 36 ns;
* ABC model: the internal quantum efficiency `Bn/(A + Bn + Cn²)` never exceeds `B/(2√(AC) + B)`.
-/

namespace WikiPhysics.AugerRecombination

open Real

theorem net_rate_equilibrium (Cn Cp n p ni : ℝ) (h : n * p = ni ^ 2) :
    (Cn * n + Cp * p) * (n * p - ni ^ 2) = 0 := by
  rw [h]; ring

/-- Kinetic threshold of the CHCC process. -/
theorem chcc_threshold (x Eg me mh : ℝ) (hme : 0 < me) (hmh : 0 < mh)
    (hE : x * (2 * me + mh) = me * (Eg * (2 * me + mh) + x)) :
    x / (2 * me + mh) = Eg * me / (me + mh) := by
  rw [div_eq_div_iff (by linarith) (by linarith)]
  linear_combination hE

theorem insb_activation :
    (0.0053 : ℝ) < 0.17 * 0.014 / (0.014 + 0.43) ∧ 0.17 * 0.014 / (0.014 + 0.43) < (0.0054 : ℝ) := by
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

theorem si_lifetime_1e19 :
    (3.5e-8 : ℝ) < 1 / (2.8e-31 * (1e19) ^ 2) ∧ 1 / (2.8e-31 * (1e19) ^ 2) < (3.6e-8 : ℝ) := by
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

/-- Upper bound of the internal quantum efficiency in the ABC model. -/
theorem iqe_le (A B C n : ℝ) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hn : 0 < n) :
    B * n / (A + B * n + C * n ^ 2) ≤ B / (2 * √(A * C) + B) := by
  set s := √(A * C) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsq : s ^ 2 = A * C := Real.sq_sqrt (by positivity)
  have h1 : 0 ≤ C * (A + C * n ^ 2 - 2 * s * n) := by
    nlinarith [sq_nonneg (s - C * n)]
  have h2 : 0 ≤ A + C * n ^ 2 - 2 * s * n := by
    by_contra hneg
    push_neg at hneg
    have := mul_neg_of_pos_of_neg hC hneg
    linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg hB.le h2]

end WikiPhysics.AugerRecombination
