import WikiPhysics.Basic

/-!
# History of the periodic table — Moseley's law and the place of cobalt

* Experimental axiom: the Kα₁ X-ray energy of cobalt, 6930.32 eV (X-ray Data Booklet,
  after Bearden 1967). The tabulated uncertainty is a few hundredths of an eV; we use
  ± 0.1 eV, which also covers rounding.
* Moseley's law with screening constant 1, E = (3/4) R (Z − 1)² with R = 13.605693 eV,
  for Z = 27 lies within a *theory* window of ± 1 % (± 69.3 eV) around the measurement.
  The window is the accuracy of Moseley's one-electron picture (the residual is −0.47 %);
  it is not an experimental error bar.
* Excluded, even by the theory window: Z = 28, the place cobalt would have if the elements
  were ordered strictly by atomic weight (Co 58.933 is heavier than Ni 58.693). The same
  number, 7438.9 eV, is what Z = 27 would give without screening, so that is excluded too.
* Worked numbers: Döbereiner's triads, Rydberg's 2n² rule for the noble gases,
  Mendeleev's correction of beryllium, and the Dulong–Petit test for the valence of indium.
-/

namespace WikiPhysics.HistoryOfThePeriodicTable

/-- The Kα₁ energy of cobalt, in eV. -/
axiom eKalphaCo : ℝ
axiom co_kalpha_measured : (pm 6930.32 0.1).mem eKalphaCo

/-- Moseley's law, in eV. -/
def moseley (Z : ℚ) : ℚ := 3 / 4 * 13.605693 * (Z - 1) ^ 2

/-- Theory window ± 1 % around the measured cobalt line. -/
def theoryWindow : Bar := pm 6930.32 69.3

theorem moseley_co_within_error_bar : theoryWindow.mem ((moseley 27 : ℚ) : ℝ) := by
  unfold theoryWindow moseley; constructor <;> push_cast <;> norm_num

theorem weight_order_excluded : ¬ theoryWindow.mem ((moseley 28 : ℚ) : ℝ) := by
  unfold theoryWindow moseley; rintro ⟨_, h⟩; push_cast at h; norm_num at h

/-- Without screening (Z instead of Z − 1) cobalt would sit at the same 7438.9 eV. -/
theorem no_screening_same_as_weight_order :
    (3 / 4 * 13.605693 * (27 : ℚ) ^ 2) = moseley 28 := by
  unfold moseley; norm_num

/-- The measured line lies above Moseley's value: the residual is between 32 and 33 eV. -/
theorem residual : 32 < eKalphaCo - ((moseley 27 : ℚ) : ℝ) ∧
    eKalphaCo - ((moseley 27 : ℚ) : ℝ) < 33 := by
  obtain ⟨h1, h2⟩ := co_kalpha_measured
  change (6930.32 : ℝ) - 0.1 ≤ eKalphaCo at h1
  change eKalphaCo ≤ (6930.32 : ℝ) + 0.1 at h2
  unfold moseley; push_cast
  constructor <;> norm_num <;> linarith

/-- Döbereiner's triads: the mean of the outer atomic weights against the middle one. -/
theorem triads :
    |(35.453 + 126.904) / 2 - (79.904 : ℚ)| < 1.3 ∧
    |(40.078 + 137.327) / 2 - (87.62 : ℚ)| < 1.1 ∧
    |(6.94 + 39.098) / 2 - (22.990 : ℚ)| < 0.03 := by
  norm_num [abs_lt]

/-- Rydberg's 1914 rule: the noble-gas atomic numbers are doubled sums of squares. -/
theorem rydberg_noble_gases :
    2 * 1 ^ 2 = 2 ∧ 2 * (1 ^ 2 + 2 ^ 2) = 10 ∧ 2 * (1 ^ 2 + 2 ^ 2 + 2 ^ 2) = 18 ∧
    2 * (1 ^ 2 + 2 ^ 2 + 2 ^ 2 + 3 ^ 2) = 36 ∧
    2 * (1 ^ 2 + 2 ^ 2 + 2 ^ 2 + 3 ^ 2 + 3 ^ 2) = 54 ∧
    2 * (1 ^ 2 + 2 ^ 2 + 2 ^ 2 + 3 ^ 2 + 3 ^ 2 + 4 ^ 2) = 86 ∧
    2 * (1 ^ 2 + 2 ^ 2 + 2 ^ 2 + 3 ^ 2 + 3 ^ 2 + 4 ^ 2 + 4 ^ 2) = 118 := by
  norm_num

/-- Mendeleev's beryllium: two thirds of 14 is between 9.3 and 9.4. -/
theorem beryllium : (9.3 : ℚ) < 14 * 2 / 3 ∧ (14 : ℚ) * 2 / 3 < 9.4 := by
  constructor <;> norm_num

/-- Dulong–Petit with indium's specific heat 0.233 J/(g·K): the trivalent weight 113.4
gives a molar heat between 26 and 27 J/(mol·K) (near 3R ≈ 24.9), while the divalent weight
75.6 gives less than 18. -/
theorem indium_dulong_petit : (26 : ℚ) < 113.4 * 0.233 ∧ (113.4 : ℚ) * 0.233 < 27 ∧
    (75.6 : ℚ) * 0.233 < 18 := by
  norm_num

end WikiPhysics.HistoryOfThePeriodicTable
