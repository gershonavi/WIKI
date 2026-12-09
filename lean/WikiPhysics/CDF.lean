import WikiPhysics.Basic

/-!
# Collider Detector at Fermilab — the top quark, predicted and found

* Experimental axiom: CDF top-quark discovery mass, 176 ± 8 (stat) ± 10 (syst) GeV
  (Phys. Rev. Lett. 74, 2626 (1995)); combined in quadrature ± 12.8 GeV (√164 < 12.81).
* Theory: the indirect electroweak (loop) value from LEP/SLC Z-pole data in 1994, m_t = 178 GeV — inside.
* Excluded: a top lighter than m_W + m_b (84.6 GeV), for which t → W b would be closed.
* Worked numbers: Δρ = 3G_F m_t²/(8√2 π²) ≈ 0.0094, the sagitta of a 40 GeV track in 1.4 T,
  the Tevatron proton speed 1 − β ≈ 1/(2γ²).
-/

namespace WikiPhysics.CDF

axiom mtop : ℝ
axiom mtop_measured : (pm 176 12.8).mem mtop

theorem quadrature : (8 : ℝ) ^ 2 + 10 ^ 2 < 12.81 ^ 2 := by norm_num

theorem loop_prediction_within_error_bar : (pm 176 12.8).mem 178 := by
  constructor <;> norm_num

theorem light_top_excluded : ¬ (pm 176 12.8).mem (80.4 + 4.2) := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

/-- Δρ for m_t = 173 GeV, with π ∈ (3.14159, 3.1416) and √2 ∈ (1.4142, 1.4143): between 0.0093 and 0.0095. -/
theorem delta_rho :
    (0.0093 : ℝ) < 3 * 1.1664e-5 * 173 ^ 2 / (8 * Real.sqrt 2 * Real.pi ^ 2) ∧
    3 * 1.1664e-5 * 173 ^ 2 / (8 * Real.sqrt 2 * Real.pi ^ 2) < (0.0095 : ℝ) := by
  have p1 := Real.pi_gt_d6; have p2 := Real.pi_lt_d6
  have s1 : (1.4142 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have s2 : Real.sqrt 2 < 1.4143 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hpi2a : (3.141592 : ℝ) ^ 2 < Real.pi ^ 2 := pow_lt_pow_left₀ p1 (by norm_num) (by norm_num)
  have hpi2b : Real.pi ^ 2 < (3.141593 : ℝ) ^ 2 := pow_lt_pow_left₀ p2 (by positivity) (by norm_num)
  have hd : 0 < 8 * Real.sqrt 2 * Real.pi ^ 2 := by positivity
  constructor
  · rw [lt_div_iff₀ hd]; nlinarith [mul_lt_mul'' s2 hpi2b (by positivity) (by positivity)]
  · rw [div_lt_iff₀ hd]; nlinarith [mul_lt_mul'' s1 hpi2a (by norm_num) (by positivity)]

/-- Sagitta L²/(8R), R = p_T/(0.2998 B): for p_T = 40 GeV, B = 1.4 T, L = 0.97 m, between 1.23 and 1.24 mm. -/
theorem sagitta : (1.23e-3 : ℝ) < 0.97 ^ 2 / (8 * (40 / (0.2998 * 1.4))) ∧
    (0.97 ^ 2 / (8 * (40 / (0.2998 * 1.4))) : ℝ) < 1.24e-3 := by
  constructor <;> norm_num

/-- Tevatron: γ = 980/0.93827 > 1044, so 1/(2γ²) < 4.6 × 10⁻⁷. -/
theorem tevatron_speed : 1 / (2 * (980 / 0.93827208816 : ℝ) ^ 2) < 4.6e-7 := by norm_num

end WikiPhysics.CDF
