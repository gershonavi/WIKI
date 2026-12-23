import WikiPhysics.Basic

/-!
# "A Dynamical Theory of the Electromagnetic Field" (Maxwell, 1865) — the speed of the waves

* Experimental axiom: Froome (1958), microwave interferometer at 72 GHz:
  c = (299 792.50 ± 0.10) km/s. This measures the speed of an electromagnetic wave directly.
* Within: Maxwell's wave equation gives v = 1/√(μ₀ε₀). With the pre-2019 values μ₀ = 4π·10⁻⁷ H/m
  (π as a hypothesis, to 11 digits) and ε₀ = 8.854187817·10⁻¹² F/m, v² = 1/(μ₀ε₀) lies inside the
  square of Froome's bar. Honest caveat: from 1983 to 2019 ε₀ was itself defined as 1/(μ₀c²) with
  the defined c, so this is a consistency check of the constants, not an independent test of
  Maxwell's theory; the physical content is that a 1958 radio-wave measurement agrees with it.
* Excluded: the two numbers Maxwell compared in 1865 — the Weber–Kohlrausch ratio of units
  (310 740 km/s) and Fizeau's value (314 858 km/s) — and also Foucault's 298 000 km/s and the aberration value 308 000 km/s,
  all as printed in §96 of the paper. Foucault's own
  quoted bar (± 500 km/s) does not contain today's c (it is off by about 3.6 bars).
* Calculations: 20 equations = 6 vector groups × 3 components + 2 scalar ones; the Weber–Kohlrausch
  value exceeds Foucault's by 4.3 %; the impedance of free space 4π·10⁻⁷·c ≈ 376.73 Ω; 34 years from
  1861 to Lorentz's 1895 force law.
-/

namespace WikiPhysics.MaxwellDynamicalTheory1865

axiom cFroome : ℝ
axiom froome1958 : (pm 299792.50 0.10).mem cFroome

/-- v² = 1/(μ₀ε₀) in m²/s² with μ₀ = 4p·10⁻⁷ and ε₀ = 8.854187817·10⁻¹². -/
noncomputable def vSq (p : ℝ) : ℝ := 1 / (4 * p * 1e-7 * 8.854187817e-12)

theorem wave_speed_within_error_bar (p : ℝ) (hp : 3.14159265358 < p ∧ p < 3.14159265359) :
    (299792.40e3 : ℝ) ^ 2 ≤ vSq p ∧ vSq p ≤ (299792.60e3 : ℝ) ^ 2 := by
  unfold vSq
  obtain ⟨h1, h2⟩ := hp
  have hpos : 0 < 4 * p * 1e-7 * 8.854187817e-12 := by positivity
  constructor
  · rw [le_div_iff₀ hpos]; nlinarith
  · rw [div_le_iff₀ hpos]; nlinarith

/-- The modern defined value lies in Froome's bar. -/
theorem defined_c_within_error_bar : (pm 299792.50 0.10).mem (299792.458 : ℝ) := by
  unfold pm Bar.mem; norm_num

theorem weber_kohlrausch_excluded : ¬ (pm 299792.50 0.10).mem (310740 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨_, h⟩; norm_num at h

theorem fizeau_excluded : ¬ (pm 299792.50 0.10).mem (314858 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨_, h⟩; norm_num at h

theorem aberration_excluded : ¬ (pm 299792.50 0.10).mem (308000 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨_, h⟩; norm_num at h

theorem foucault_excluded : ¬ (pm 299792.50 0.10).mem (298000 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨h, _⟩; norm_num at h

/-- Foucault's own bar (298 000 ± 500 km/s) misses today's c. -/
theorem foucault_bar_misses_c : ¬ (pm 298000 500).mem (299792.458 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨_, h⟩; norm_num at h

/-- Six vector groups of three components plus two scalar equations. -/
theorem twenty_equations : 6 * 3 + 2 = 20 := by norm_num

/-- Weber–Kohlrausch exceeds Foucault by between 4.2 % and 4.3 %. -/
theorem wk_over_foucault : (1.042 : ℝ) < 310740 / 298000 ∧ (310740 : ℝ) / 298000 < 1.043 := by
  constructor <;> norm_num

/-- Impedance of free space μ₀c = 4π·10⁻⁷·299792458 between 376.730 and 376.731 Ω. -/
theorem impedance_free_space (p : ℝ) (hp : 3.14159265358 < p ∧ p < 3.14159265359) :
    376.730 < 4 * p * 1e-7 * 299792458 ∧ 4 * p * 1e-7 * 299792458 < 376.731 := by
  obtain ⟨h1, h2⟩ := hp; constructor <;> nlinarith

theorem years_to_lorentz : (1895 : ℕ) - 1861 = 34 := by norm_num

end WikiPhysics.MaxwellDynamicalTheory1865
