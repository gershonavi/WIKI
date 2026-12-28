import WikiPhysics.Basic

/-!
# Ohm's law — חוק אוהם

* `series_parallel`, `worked_circuit`; `local_form`: V = Eℓ, I = JA, R = ρℓ/A give E = ρJ.
* `drude_steady`: the steady solution of p′ = −eE − p/τ; `drude_relaxation`: the full solution.
* `copper_drift`: drift speed 0.0735 mm/s at 1 A/mm²; `rc_impedance`; `battery`; `conductance_quantum`: h/(2e²) = 12906 Ω.

**Experimental axiom (bar is OURS)**: the exponent s in (driving force) ∝ (current)^s found by H. Cavendish in 1773–1781. Four values are recorded: 1.08, 1.03, 0.976, 1.00
(arXiv:1504.07437, which also explains that they are not four independent experiments). No uncertainty was given; the bar is the range of the values.
`ohm_exponent_within_error_bar`: s = 1 lies inside; `square_law_excluded`: s = 2 and s = 1/2 do not.

**Not checked:** band theory, the independence of τ from the field (argued by orders of magnitude), non-ohmic devices.
-/

namespace WikiPhysics.OhmLaw

noncomputable section

theorem series_parallel (V I R1 R2 : ℝ) (h1 : R1 ≠ 0) (h2 : R2 ≠ 0) (h3 : R1 + R2 ≠ 0) (h : I = V / R1 + V / R2) : V = I * (R1 * R2 / (R1 + R2)) := by
  rw [h]
  first | (field_simp; done) | (field_simp; ring1)

theorem worked_circuit : (1 / (1 / 6 + 1 / 3) : ℚ) = 2 ∧ (12 / (2 + 2) : ℚ) = 3 ∧ (6 / 6 + 6 / 3 : ℚ) = 3 := by norm_num

theorem local_form (E J l A ρ : ℝ) (hl : l ≠ 0) (hA : A ≠ 0) (h : E * l = J * A * (ρ * l / A)) : E = ρ * J := by
  have h1 : J * A * (ρ * l / A) = ρ * J * l := by
    first | (field_simp; done) | (field_simp; ring1)
  rw [h1] at h
  exact mul_right_cancel₀ hl h

theorem drude_steady (q F τ p : ℝ) (hτ : τ ≠ 0) (h : -(q * F) - p / τ = 0) : p = -(q * F * τ) := by
  have h1 : p / τ * τ = p := div_mul_cancel₀ p hτ
  linear_combination -τ * h - h1

theorem drude_relaxation (q F τ t : ℝ) (hτ : τ ≠ 0) :
    HasDerivAt (fun s : ℝ => -(q * F * τ) * (1 - Real.exp (-s / τ))) (-(q * F) - (-(q * F * τ) * (1 - Real.exp (-t / τ))) / τ) t := by
  have h1 : HasDerivAt (fun s : ℝ => -s / τ) (-1 / τ) t := ((hasDerivAt_id' t).neg).div_const τ
  have h2 := ((h1.exp).const_sub 1).const_mul (-(q * F * τ))
  convert h2 using 1
  first | (field_simp; done) | (field_simp; ring1)

theorem copper_drift : (7.3e-5 : ℝ) < 1e6 / (8.49e28 * e) ∧ 1e6 / (8.49e28 * e) < (7.4e-5 : ℝ) := by
  unfold e; constructor <;> norm_num

theorem battery : (12.6 - 200 * 0.01 : ℚ) = 10.6 := by norm_num

theorem rc_impedance : (333 : ℝ) ^ 2 < 100 ^ 2 + 318.3 ^ 2 ∧ (100 ^ 2 + 318.3 ^ 2 : ℝ) < 334 ^ 2 := by constructor <;> norm_num

theorem conductance_quantum : |h / (2 * e ^ 2) - (12906.4 : ℝ)| < 0.1 := by
  unfold h e; rw [abs_lt]; constructor <;> norm_num

axiom s_cavendish : ℝ
/-- range of the recorded values; our bar -/
axiom s_cavendish_bar : (0.976 : ℝ) ≤ s_cavendish ∧ s_cavendish ≤ 1.08

theorem ohm_exponent_within_error_bar : (0.976 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1.08 := by constructor <;> norm_num

theorem square_law_excluded : s_cavendish < 2 ∧ 1 / 2 < s_cavendish := by
  obtain ⟨a, b⟩ := s_cavendish_bar
  constructor
  · exact lt_of_le_of_lt b (by norm_num)
  · exact lt_of_lt_of_le (by norm_num) a

end

end WikiPhysics.OhmLaw
