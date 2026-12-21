import WikiPhysics.Basic

/-!
# Ultra low expansion glass (ULE) — expansion, elastic consistency and reference cavities

* Experimental axiom: the coefficient of thermal expansion of ULE between 5 and 35 °C,
  0 ± 30·10⁻⁹ /K. Honest note: this is Corning's specification band for the product, not a
  single measurement with a statistical uncertainty.
* Within (honest note: consistency only): the article's typical value "about 10⁻⁸ /K" lies inside
  the specification band.
* Excluded: fused silica (0.52·10⁻⁶ /K), borosilicate (3.25·10⁻⁶ /K) and soda-lime glass.
* Calculations (internal consistency of the quoted data): thermal diffusivity k/(ρc);
  specific stiffness E/(ρg) as a length; shear modulus E/(2(1+ν)) and bulk modulus
  E/(3(1−2ν)); conversion of the stress-optical coefficient to psi; the Fahrenheit values;
  thermal-shock limit σ(1−ν)/(Eα); expansion of a 2.4 m mirror per kelvin; frequency drift
  ναΔT of a 1550 nm reference cavity.
-/

namespace WikiPhysics.UltraLowExpansionGlass

axiom alphaULE : ℝ
axiom corning_spec : (pm 0 30e-9).mem alphaULE

theorem typical_value_within_error_bar : (pm 0 30e-9).mem (1e-8 : ℝ) := by
  unfold pm Bar.mem; constructor <;> norm_num

theorem fused_silica_excluded : ¬ (pm 0 30e-9).mem (0.52e-6 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨_, h⟩; norm_num at h

theorem borosilicate_excluded : ¬ (pm 0 30e-9).mem (3.25e-6 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨_, h⟩; norm_num at h

theorem soda_lime_excluded : ¬ (pm 0 30e-9).mem (9e-6 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨_, h⟩; norm_num at h

/-- Thermal diffusivity k/(ρc) = 1.31/(2210·767) m²/s is 0.0077–0.0078 cm²/s (quoted: 0.0079). -/
theorem diffusivity :
    (0.0077 : ℝ) < 1.31 / (2210 * 767) * 1e4 ∧ (1.31 / (2210 * 767) * 1e4 : ℝ) < 0.0078 := by
  constructor <;> norm_num

/-- Specific stiffness E/(ρg) = 3.11–3.12·10⁶ m, as quoted. -/
theorem specific_stiffness :
    (3.11e6 : ℝ) < 67.6e9 / (2210 * 9.80665) ∧ (67.6e9 / (2210 * 9.80665) : ℝ) < 3.12e6 := by
  constructor <;> norm_num

/-- Isotropic elasticity: G = E/(2(1+ν)) = 28.8–28.9 GPa (quoted 29.0). -/
theorem shear_modulus :
    (28.8 : ℝ) < 67.6 / (2 * (1 + 0.17)) ∧ (67.6 / (2 * (1 + 0.17)) : ℝ) < 28.9 := by
  constructor <;> norm_num

/-- K = E/(3(1−2ν)) = 34.1–34.2 GPa, as quoted. -/
theorem bulk_modulus :
    (34.1 : ℝ) < 67.6 / (3 * (1 - 2 * 0.17)) ∧ (67.6 / (3 * (1 - 2 * 0.17)) : ℝ) < 34.2 := by
  constructor <;> norm_num

/-- 4.15 (nm/cm)/(kg/cm²) × 0.070307 (kg/cm² per psi) = 0.291–0.292 (nm/cm)/psi. -/
theorem stress_optical_psi : (0.291 : ℝ) < 4.15 * 0.070307 ∧ (4.15 * 0.070307 : ℝ) < 0.292 := by
  constructor <;> norm_num

theorem strain_point_F : (890 : ℝ) * 9 / 5 + 32 = 1634 := by norm_num
theorem softening_point_F : (1490 : ℝ) * 9 / 5 + 32 = 2714 := by norm_num
theorem annealing_point_F : (1000 : ℝ) * 9 / 5 + 32 = 1832 := by norm_num

/-- Even at the edge of the specification the thermal-shock limit exceeds 20 000 K. -/
theorem thermal_shock : (20000 : ℝ) < 49.8e6 * 0.83 / (67.6e9 * 30e-9) := by norm_num

/-- A 2.4 m mirror changes by at most 72 nm per kelvin (fused silica: 1248 nm). -/
theorem hubble_ule : (30e-9 : ℝ) * 2.4e9 = 72 := by norm_num
theorem hubble_fused_silica : (0.52e-6 : ℝ) * 2.4e9 = 1248 := by norm_num

/-- A 1550 nm (193.4 THz) cavity with α = 3·10⁻⁸ /K drifts 5802 Hz per millikelvin. -/
theorem cavity_drift : (30e-9 : ℝ) * 1e-3 * 1.934e14 = 5802 := by norm_num

end WikiPhysics.UltraLowExpansionGlass
