import WikiPhysics.Basic

/-!
# Metallization pressure (לחץ מתכתיות)

* Clausius–Mossotti: (ε − 1)/(ε + 2) = x ⇔ ε = (1 + 2x)/(1 − x); ε → ∞ as x → 1
  (Herzfeld's polarization catastrophe).
* Herzfeld molar volume R_m = (4π/3)N_A α:
  xenon (α = 4.044 Å³) 10.1–10.3 cm³/mol; atomic hydrogen (α = 0.6668 Å³) 1.67–1.69 cm³/mol,
  i.e. a density of about 0.6 g/cm³; H₂ (α = 0.805 Å³) about 2.03 cm³/mol.
* Among the tabulated elements neon has the largest metallization pressure.
* Xenon: conductivity measurements put metallization between 120 and 155 GPa.
  The 1979 claim of metallic xenon at 33 GPa is excluded.
-/

namespace WikiPhysics.MetallizationPressure

open Real

/-! ## Clausius–Mossotti and the Herzfeld criterion -/

theorem clausius_mossotti_inverse (x : ℝ) (hx : x ≠ 1) :
    ((1 + 2 * x) / (1 - x) - 1) / ((1 + 2 * x) / (1 - x) + 2) = x := by
  have h1 : (1 : ℝ) - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  have h2 : (1 + 2 * x) / (1 - x) + 2 = 3 / (1 - x) := by
    field_simp; ring
  rw [h2]
  field_simp
  ring

/-- Local-field step: P = nα(E + P/3ε₀) ⇒ P(1 − nα/3ε₀) = nαE; with x = nα/3ε₀ the
susceptibility is 3x/(1 − x), so ε = 1 + 3x/(1 − x) = (1 + 2x)/(1 − x). -/
theorem epsilon_from_local_field (x : ℝ) (hx : x ≠ 1) :
    1 + 3 * x / (1 - x) = (1 + 2 * x) / (1 - x) := by
  have h1 : (1 : ℝ) - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  field_simp; ring

/-- Xenon, α = 4.044 × 10⁻²⁴ cm³. -/
theorem herzfeld_xenon :
    10.1 < 4 * π / 3 * NA * 4.044e-24 ∧ 4 * π / 3 * NA * 4.044e-24 < 10.3 := by
  have h1 := Real.pi_gt_d2
  have h2 := Real.pi_lt_d2
  unfold NA; constructor <;> nlinarith

/-- Atomic hydrogen, α = 0.6668 × 10⁻²⁴ cm³. -/
theorem herzfeld_H_atom :
    1.67 < 4 * π / 3 * NA * 0.6668e-24 ∧ 4 * π / 3 * NA * 0.6668e-24 < 1.69 := by
  have h1 := Real.pi_gt_d2
  have h2 := Real.pi_lt_d2
  unfold NA; constructor <;> nlinarith

/-- 1.008 g/mol over 1.67–1.69 cm³/mol: 0.59–0.61 g/cm³. -/
theorem herzfeld_H_density : 0.59 < (1.008 : ℝ) / 1.69 ∧ (1.008 : ℝ) / 1.67 < 0.61 := by
  constructor <;> norm_num

theorem herzfeld_H2 :
    2.02 < 4 * π / 3 * NA * 0.805e-24 ∧ 4 * π / 3 * NA * 0.805e-24 < 2.04 := by
  have h1 := Real.pi_gt_d2
  have h2 := Real.pi_lt_d2
  unfold NA; constructor <;> nlinarith

/-! ## The table -/

/-- Metallization pressures in units of 0.1 GPa (Mbar × 1000), in the order
H, He, B, C, O, F, Ne, Si, P, S, Cl, Ar, Ge, As, Se, Br, Kr, Te, I, Xe. -/
def table : List ℕ :=
  [4470, 329000, 1600, 11000, 960, 25000, 2084000, 120, 48, 830, 2000, 5100, 110, 22, 230,
    250, 3100, 40, 160, 1300]

theorem neon_largest : ∀ p ∈ table, p ≤ 2084000 := by decide

theorem one_megabar : (1 : ℝ) * 100 = 100 := by norm_num

/-! ## Xenon -/

/-- Onset of metallic conduction in solid xenon (GPa), several diamond-anvil experiments. -/
axiom P_Xe : ℝ
axiom P_Xe_bar : (Bar.mk 120 155).mem P_Xe

/-- Nelson & Ruoff (1979), "Metallic xenon at static pressures": 33 GPa — excluded. -/
theorem nelson_ruoff_excluded : ¬ (Bar.mk 120 155).mem 33 := by
  unfold Bar.mem; norm_num

/-- The table value 1.3 Mbar lies in the band. -/
theorem table_xenon_within_error_bar : (Bar.mk 120 155).mem 130 := by
  unfold Bar.mem; norm_num

theorem above_earth_core_fraction : 120 / 360 ≤ P_Xe / 360 := by
  have := P_Xe_bar; unfold Bar.mem at this
  have h := this.1
  linarith [div_le_div_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 360)]

end WikiPhysics.MetallizationPressure
