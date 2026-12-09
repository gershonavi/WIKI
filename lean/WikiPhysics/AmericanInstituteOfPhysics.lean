import WikiPhysics.Basic

/-!
# American Institute of Physics — the speed of sound (Newton vs Laplace)

* Bar: the two standard values for the speed of sound in dry air at 0 °C published in the
  Journal of the Acoustical Society of America, 331.45 m/s (Hardy, Telfair, Pielemeier 1942) and
  331.29 m/s (Wong 1986). We use the interval between them as the bar; this is the spread between two
  standard values, not one experiment's error bar, as the article says.
* Theory: Laplace's adiabatic sound speed c = √(γRT/M) with γ = 7/5, M = 0.0289647 kg/mol → 331.32 m/s — inside.
* Excluded: Newton's isothermal value √(RT/M) = 280.0 m/s.
* Worked numbers: 343.2 m/s at 20 °C, 972 m/s in helium, the Rayleigh limit of a 2.4 m telescope.
-/

namespace WikiPhysics.AmericanInstituteOfPhysics

axiom c0 : ℝ
axiom c0_measured : (Bar.mk 331.29 331.45).mem c0

noncomputable def cSq (g T M : ℝ) : ℝ := g * 8.314462618 * T / M

theorem laplace_sq : (331.31 : ℝ) ^ 2 < cSq 1.4 273.15 0.0289647 ∧ cSq 1.4 273.15 0.0289647 < (331.33 : ℝ) ^ 2 := by
  unfold cSq; constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

theorem laplace_within_error_bar : (Bar.mk 331.29 331.45).mem (Real.sqrt (cSq 1.4 273.15 0.0289647)) := by
  obtain ⟨h1, h2⟩ := laplace_sq
  have l : (331.31 : ℝ) < Real.sqrt (cSq 1.4 273.15 0.0289647) := Real.lt_sqrt_of_sq_lt h1
  have u : Real.sqrt (cSq 1.4 273.15 0.0289647) < 331.33 := by
    rw [Real.sqrt_lt' (by norm_num)]; exact h2
  constructor
  · change (331.29:ℝ) ≤ _; linarith
  · change _ ≤ (331.45:ℝ); linarith

theorem newton_excluded : ¬ (Bar.mk 331.29 331.45).mem (Real.sqrt (cSq 1 273.15 0.0289647)) := by
  have h : cSq 1 273.15 0.0289647 < (281 : ℝ) ^ 2 := by
    unfold cSq; rw [div_lt_iff₀ (by norm_num)]; norm_num
  have u : Real.sqrt (cSq 1 273.15 0.0289647) < 281 := by rw [Real.sqrt_lt' (by norm_num)]; exact h
  rintro ⟨h1, _⟩; change (331.29:ℝ) ≤ _ at h1; linarith

/-- γ for a diatomic ideal gas: c_p/c_V = (7/2)/(5/2). -/
theorem gamma_diatomic : (7 / 2 : ℝ) / (5 / 2) = 1.4 := by norm_num

/-- At 20 °C: c² between 343.2² and 343.3². -/
theorem room_temperature : (343.2 : ℝ) ^ 2 < cSq 1.4 293.15 0.0289647 ∧ cSq 1.4 293.15 0.0289647 < (343.3 : ℝ) ^ 2 := by
  unfold cSq; constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

/-- Helium (γ = 5/3, M = 4.0026 g/mol): c² between 972² and 973². -/
theorem helium : (972 : ℝ) ^ 2 < cSq (5 / 3) 273.15 0.0040026 ∧ cSq (5 / 3) 273.15 0.0040026 < (973 : ℝ) ^ 2 := by
  unfold cSq; constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

/-- Rayleigh limit 1.22 λ/D for Hubble: 1.22 · 550e-9/2.4 rad. -/
theorem hubble_rayleigh : (2.79e-7 : ℝ) < 1.22 * 550e-9 / 2.4 ∧ (1.22 * 550e-9 / 2.4 : ℝ) < 2.80e-7 := by
  constructor <;> norm_num

end WikiPhysics.AmericanInstituteOfPhysics
