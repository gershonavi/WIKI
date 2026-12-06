import WikiPhysics.Basic

/-!
# Self-organized criticality — worked algebra and numbers

* BTW toppling conserves sand in the interior (−4 at the site, +1 at each of 4 neighbours);
* the binary branching process: branching ratio σ = 2p, mean avalanche size 1/(1 − σ);
* at criticality (p = ½) the size generating function G = (1 − √(1 − x²))/x solves
  xG² − 2G + x = 0, and the first probabilities are 1/2, 1/8, 1/16, 5/128 (Catalan numbers);
* Gutenberg–Richter with b = 1 and log E = 1.5M + const gives N(>E) ∝ E^{−2/3};
* neuronal avalanches (Beggs & Plenz 2003): branching parameter and size exponent.
-/

namespace WikiPhysics.SelfOrganizedCriticality

/-- Toppling at an interior site moves 4 grains to 4 neighbours: total unchanged. -/
theorem toppling_conserves (z c n e s w : ℤ) :
    (z - 4) + (n + 1) + (e + 1) + (s + 1) + (w + 1) + c = z + n + e + s + w + c := by ring

/-- Mean total progeny of a subcritical branching process: 1 + σ + σ² + … = 1/(1 − σ);
the partial sums satisfy (1 − σ)(1 + σ + … + σⁿ) = 1 − σⁿ⁺¹. -/
theorem geometric (σ : ℝ) (n : ℕ) : (1 - σ) * (∑ k ∈ Finset.range (n + 1), σ ^ k) = 1 - σ ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

/-- σ = 0.9 gives mean avalanche size 1/(1 − 0.9) = 10. -/
theorem mean_size_09 : (1 : ℝ) / (1 - 0.9) = 10 := by norm_num

/-- Critical generating function: with S² = 1 − x², G = (1 − S)/x solves xG² − 2G + x = 0. -/
theorem critical_gf (x S : ℝ) (hx : x ≠ 0) (hS : S ^ 2 = 1 - x ^ 2) :
    x * ((1 - S) / x) ^ 2 - 2 * ((1 - S) / x) + x = 0 := by
  field_simp
  nlinarith [hS]

/-- Exact avalanche-size probabilities at p = ½: P(2k+1) = C_k / 2^(2k+1) with Catalan numbers
1, 1, 2, 5: 1/2, 1/8, 2/32, 5/128. -/
theorem first_probs : (1 : ℚ) / 2 ^ 1 = 1 / 2 ∧ (1 : ℚ) / 2 ^ 3 = 1 / 8 ∧ (2 : ℚ) / 2 ^ 5 = 1 / 16 ∧
    (5 : ℚ) / 2 ^ 7 = 5 / 128 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Catalan recursion check: C₃ = C₀C₂ + C₁C₁ + C₂C₀ = 2 + 1 + 2 = 5, C₄ = 14. -/
theorem catalan : 1 * 2 + 1 * 1 + 2 * 1 = 5 ∧ 1 * 5 + 1 * 2 + 2 * 1 + 5 * 1 = 14 := by
  constructor <;> norm_num

/-- Gutenberg–Richter: log N = a − bM and log E = 1.5M + c give log N = a' − (b/1.5) log E;
for b = 1 the exponent is 2/3. -/
theorem gr_energy (a b c logE : ℝ) :
    a - b * ((logE - c) / 1.5) = (a + b * c / 1.5) - b / 1.5 * logE ∧ (1 : ℝ) / 1.5 = 2 / 3 := by
  constructor
  · ring
  · norm_num

/-- Beggs & Plenz (2003): branching parameter σ = 1.04 ± 0.19 (single-electrode triggers). -/
axiom sigmaCortex : ℝ
axiom sigmaCortex_measured : (pm 1.04 0.19).mem sigmaCortex

/-- Critical branching σ = 1 is inside the error bar. -/
theorem critical_within_error_bar : (pm 1.04 0.19).mem 1 := by constructor <;> norm_num

/-- A strongly subcritical network (σ = ½) is excluded. -/
theorem subcritical_excluded : ¬ (pm 1.04 0.19).mem 0.5 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

/-- Beggs & Plenz (2003), acute slices, LFP: size exponent 1.50 ± 0.08. -/
axiom tauCortex : ℝ
axiom tauCortex_measured : (pm 1.50 0.08).mem tauCortex

/-- Mean-field (critical branching) exponent 3/2 lies inside. -/
theorem mean_field_tau_within_error_bar : (pm 1.50 0.08).mem (3 / 2) := by constructor <;> norm_num

/-- The 2D BTW sandpile exponent (≈ 1.29) is excluded. -/
theorem btw2d_tau_excluded : ¬ (pm 1.50 0.08).mem 1.29 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

end WikiPhysics.SelfOrganizedCriticality
