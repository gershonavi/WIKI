import WikiPhysics.Basic

/-!
# Glass-to-metal seals — expansion mismatch, Dumet wire, mercury

* Experimental axiom: the standard atomic weight of tungsten, Ar(W) = 183.84 ± 0.01
  (IUPAC/CIAAW). Tungsten is the classic matched-seal metal for borosilicate glass.
* Within: the isotopic mean of ¹⁸⁰W, ¹⁸²W, ¹⁸³W, ¹⁸⁴W, ¹⁸⁶W (abundances 0.12, 26.50, 14.31,
  30.64, 28.43 %), 183.8418. Honest note: a consistency check between two IUPAC tables.
* Excluded: the mean of the mass numbers (183), the most abundant isotope ¹⁸⁴W (183.951) and
  molybdenum (95.95).
* Calculations: radial stress at the surface of a wire sealed in glass,
  p = Δα ΔT / ((1 + ν_g)/E_g + (1 − ν_m)/E_m), for copper in soda-lime (≈ 164 MPa tension);
  copper volume fraction and radial expansion of Dumet wire (≈ 7.3 ppm/K); stress passed through
  a Houskeeper knife edge; Torricelli's mercury column (760 mm); capillary depression of
  non-wetting mercury in a 1 mm tube (≈ 11 mm).
-/

namespace WikiPhysics.GlassToMetalSeal

axiom arW : ℝ
axiom ciaaw_tungsten : (pm 183.84 0.01).mem arW

theorem isotopic_mean_within_error_bar :
    (pm 183.84 0.01).mem
      (((179.946706 : ℝ) * 0.12 + 181.948206 * 26.50 + 182.950224 * 14.31 +
        183.950933 * 30.64 + 185.954365 * 28.43) / 100) := by
  unfold pm Bar.mem; constructor <;> norm_num

theorem abundances_sum : (0.12 : ℝ) + 26.50 + 14.31 + 30.64 + 28.43 = 100 := by norm_num

theorem mass_number_mean_excluded :
    ¬ (pm 183.84 0.01).mem (((180 : ℝ) + 182 + 183 + 184 + 186) / 5) := by
  unfold pm Bar.mem; rintro ⟨h, _⟩; norm_num at h

theorem w184_excluded : ¬ (pm 183.84 0.01).mem (183.950933 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨_, h⟩; norm_num at h

theorem molybdenum_excluded : ¬ (pm 183.84 0.01).mem (95.95 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨h, _⟩; norm_num at h

/-- Copper (α 16.5, E 120 GPa, ν 0.34) in soda-lime glass (α 9.0, E 70 GPa, ν 0.22), ΔT 500 K. -/
theorem copper_wire_stress :
    (163e6 : ℝ) < 7.5e-6 * 500 / (1.22 / 70e9 + 0.66 / 120e9) ∧
      (7.5e-6 : ℝ) * 500 / (1.22 / 70e9 + 0.66 / 120e9) < 164e6 := by
  constructor <;> norm_num

/-- Dumet: 25 wt % Cu (8.96 g/cm³) on alloy 42 (8.11 g/cm³). -/
theorem dumet_copper_volume_fraction :
    (0.231 : ℝ) < (0.25 / 8.96) / (0.25 / 8.96 + 0.75 / 8.11) ∧
      (0.25 / 8.96 : ℝ) / (0.25 / 8.96 + 0.75 / 8.11) < 0.232 := by
  constructor <;> norm_num

theorem dumet_radial_expansion :
    (7.27 : ℝ) < 0.2318 * 16.5 + (1 - 0.2318) * 4.5 ∧
      (0.2318 : ℝ) * 16.5 + (1 - 0.2318) * 4.5 < 7.29 := by
  constructor <;> norm_num

/-- Knife edge: copper yield 70 MPa × 20 μm edge spread over 1 mm of glass. -/
theorem knife_edge : (70e6 : ℝ) * 20e-6 / 1e-3 = 1.4e6 := by norm_num

/-- Torricelli: h = p₀ / (ρ g) with standard ρ(Hg, 0 °C) and g. -/
theorem torricelli_column :
    (0.7599 : ℝ) < 101325 / (13595.1 * 9.80665) ∧ (101325 : ℝ) / (13595.1 * 9.80665) < 0.7601 := by
  constructor <;> norm_num

/-- Capillary depression 2γ|cos θ| / (ρ g r), γ 0.485 N/m, θ 140° (|cos θ| ≈ 0.766), r 0.5 mm. -/
theorem mercury_depression :
    (0.0111 : ℝ) < 2 * 0.485 * 0.766 / (13534 * 9.81 * 0.5e-3) ∧
      (2 : ℝ) * 0.485 * 0.766 / (13534 * 9.81 * 0.5e-3) < 0.0113 := by
  constructor <;> norm_num

end WikiPhysics.GlassToMetalSeal
