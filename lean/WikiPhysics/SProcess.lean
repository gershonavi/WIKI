import WikiPhysics.Basic

/-!
# s-process (תהליך s)

Exact statements:
* `saturation`: `N = F/σ (1 - e^{-σ τ})` solves `N' = F - σ N`;
* `steady`: a vanishing derivative gives `σ N` equal to that of the neighbour;
* `lead_cycle`: mass and charge balance of the terminating cycle: 4 neutrons = one alpha particle + 2 electrons;
* `capture_time`, `technetium`: worked numbers.

Experiment (axioms): Maxwellian averaged cross sections at 30 keV of 122, 123, 124 Te, in mb: 295, 832, 155, with bars of 2 %
(**ours**; the published accuracy is about 1 %, Wisshak et al., PRC 45, 2470, 1992).
* `sigma_n_within_error_bar`: with the solar abundances 0.124, 0.0428, 0.229 (per 10⁶ Si) the products σN of the three
  s-only isotopes agree within 8 %, although the cross sections differ by a factor of more than five.
The cross sections and abundances are from memory; the 1 % agreement of the full calculation was looked up.
-/

namespace WikiPhysics.SProcess

noncomputable section

open Real

theorem saturation (F s t : ℝ) (hs : s ≠ 0) :
    HasDerivAt (fun t => F / s * (1 - exp (-s * t))) (F - s * (F / s * (1 - exp (-s * t)))) t := by
  have h0 : HasDerivAt (fun t : ℝ => -s * t) (-s) t := by
    simpa using (hasDerivAt_id t).const_mul (-s)
  have h := (h0.exp.const_sub 1).const_mul (F / s)
  convert h using 1
  first
    | (field_simp; ring)
    | field_simp

theorem steady (s1 n1 s2 n2 : ℝ) (h : s1 * n1 - s2 * n2 = 0) : s2 * n2 = s1 * n1 := by linarith

/-- (mass number, charge): 4 n → ⁴He + 2 e⁻ -/
theorem lead_cycle : ((4 : ℤ) * 1, (4 : ℤ) * 0) = (4 + 2 * 0, 2 + 2 * (-1)) := by norm_num

/-- time between captures in years: density 1e14 per m³, 2e-29 m², 2.4e6 m/s, year 3.156e7 s -/
theorem capture_time : (6.5 : ℝ) < 1 / (1e14 * 2e-29 * 2.4e6) / 3.156e7 ∧
    (1 / (1e14 * 2e-29 * 2.4e6) / 3.156e7 : ℝ) < (6.7 : ℝ) := by norm_num

/-- after 5 half-lives of 211 000 years (1.055 million years) 1/32 is left -/
theorem technetium : ((1 : ℝ) / 2) ^ 5 = 0.03125 ∧ (5 * 211000 : ℝ) = 1055000 := by norm_num

/-! ## Tellurium -/

axiom s122 : ℝ
axiom s122_bar : (pm 295 5.9).mem s122
axiom s123 : ℝ
axiom s123_bar : (pm 832 16.6).mem s123
axiom s124 : ℝ
axiom s124_bar : (pm 155 3.1).mem s124

theorem sigma_n_within_error_bar :
    |s122 * 0.124 / (s123 * 0.0428) - 1| < (0.08 : ℝ) ∧ |s124 * 0.229 / (s123 * 0.0428) - 1| < (0.08 : ℝ) := by
  have a1 : (295 - 5.9 : ℝ) ≤ s122 := s122_bar.1
  have a2 : s122 ≤ (295 + 5.9 : ℝ) := s122_bar.2
  have b1 : (832 - 16.6 : ℝ) ≤ s123 := s123_bar.1
  have b2 : s123 ≤ (832 + 16.6 : ℝ) := s123_bar.2
  have c1 : (155 - 3.1 : ℝ) ≤ s124 := s124_bar.1
  have c2 : s124 ≤ (155 + 3.1 : ℝ) := s124_bar.2
  norm_num at a1 a2 b1 b2 c1 c2
  have hp : (0 : ℝ) < s123 * 0.0428 := by nlinarith
  constructor
  · rw [abs_lt]
    constructor
    · have : (0.92 : ℝ) < s122 * 0.124 / (s123 * 0.0428) := by rw [lt_div_iff₀ hp]; linarith
      linarith
    · have : s122 * 0.124 / (s123 * 0.0428) < (1.08 : ℝ) := by rw [div_lt_iff₀ hp]; linarith
      linarith
  · rw [abs_lt]
    constructor
    · have : (0.92 : ℝ) < s124 * 0.229 / (s123 * 0.0428) := by rw [lt_div_iff₀ hp]; linarith
      linarith
    · have : s124 * 0.229 / (s123 * 0.0428) < (1.08 : ℝ) := by rw [div_lt_iff₀ hp]; linarith
      linarith

/-- the cross sections themselves are very different -/
theorem not_equal_outside_error_bar : 5 * s124 < s123 := by
  have b1 : (832 - 16.6 : ℝ) ≤ s123 := s123_bar.1
  have c2 : s124 ≤ (155 + 3.1 : ℝ) := s124_bar.2
  norm_num at b1 c2
  linarith

end

end WikiPhysics.SProcess
