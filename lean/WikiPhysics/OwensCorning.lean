import WikiPhysics.Basic

/-!
# Owens Corning — thermal conductivity of fibrous glass, R-values, composites

* Experimental axiom: the thermal conductivity of NIST SRM 1450d (high-density fibrous-glass
  board) at a mean temperature of 297.15 K, from the certified equation
  λ = 1.10489 × 10⁻⁴ · T W/(m·K) with a relative expanded uncertainty of 1.0 % (k = 2):
  λ(297.15 K) = 0.032832 ± 0.000328 W/(m·K).
* Within (honest note: a sensitivity check with the certificate's own equation, not an
  independent measurement): the same board at 300 K.
* Excluded: the board at 301 K, still air at room temperature (≈ 0.026 W/(m·K)) and the
  conductivity implied by an R-13 batt of 3.5 in (≈ 0.0388).
* Calculations: R = L/λ for a 25.4 mm board (≈ 0.774 m²K/W, i.e. R-4.39 per inch in US units);
  the R-13 batt in SI units (2.29 m²K/W); wall heat loss Q = AΔT/R; rule of mixtures for
  E-glass/epoxy (37.5 GPa along, 5.76 GPa across); capacity factor of the Delmar solar array.
-/

namespace WikiPhysics.OwensCorning

axiom lambda1450d : ℝ
axiom nist_srm1450d : (pm 0.032832 0.000328).mem lambda1450d

theorem board_at_300K_within_error_bar : (pm 0.032832 0.000328).mem ((1.10489e-4 : ℝ) * 300) := by
  unfold pm Bar.mem; constructor <;> norm_num

theorem board_at_301K_excluded : ¬ (pm 0.032832 0.000328).mem ((1.10489e-4 : ℝ) * 301) := by
  unfold pm Bar.mem; rintro ⟨_, h⟩; norm_num at h

theorem still_air_excluded : ¬ (pm 0.032832 0.000328).mem (0.026 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨h, _⟩; norm_num at h

theorem r13_batt_excluded : ¬ (pm 0.032832 0.000328).mem ((0.0889 : ℝ) / (13 / 5.678)) := by
  unfold pm Bar.mem; rintro ⟨_, h⟩; norm_num at h

/-- Thermal resistance of a 25.4 mm board, for every λ in the bar: between 0.765 and 0.782 m²K/W. -/
theorem board_r_value : (0.765 : ℝ) < 0.0254 / lambda1450d ∧ 0.0254 / lambda1450d < 0.782 := by
  obtain ⟨h1, h2⟩ := nist_srm1450d
  have hpos : (0 : ℝ) < lambda1450d := by linarith
  constructor
  · rw [lt_div_iff₀ hpos]; linarith
  · rw [div_lt_iff₀ hpos]; linarith

/-- R-13 in SI units and the heat loss of 100 m² of wall at ΔT = 20 K. -/
theorem r13_wall :
    (2.289 : ℝ) < 13 / 5.678 ∧ (13 : ℝ) / 5.678 < 2.290 ∧
      (873 : ℝ) < 100 * 20 / (13 / 5.678) ∧ (100 : ℝ) * 20 / (13 / 5.678) < 874 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Rule of mixtures, V_f = 0.5, E_f = 72 GPa, E_m = 3 GPa. -/
theorem rule_of_mixtures :
    (0.5 : ℝ) * 72 + 0.5 * 3 = 37.5 ∧ (1 : ℝ) / (0.5 / 72 + 0.5 / 3) = 5.76 := by
  constructor <;> norm_num

/-- 2.7 MW array producing 3.3 GWh per year: capacity factor between 13.9 % and 14.0 %. -/
theorem capacity_factor :
    (0.139 : ℝ) < 3.3e6 / (2700 * 8760) ∧ (3.3e6 : ℝ) / (2700 * 8760) < 0.140 := by
  constructor <;> norm_num

end WikiPhysics.OwensCorning
