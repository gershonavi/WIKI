import WikiPhysics.Basic

/-!
# Phosphosilicate glass — mobile-ion threshold shift, Bioglass 45S5, network connectivity

* Experimental axiom: the standard atomic weight of bismuth, Ar(Bi) = 208.98040 ± 0.00001
  (CIAAW/IUPAC); bismuth-doped phosphosilicate fibres are studied as laser gain media.
* Within (honest note: bismuth has a single primordial isotope, so this is an identity check
  between the CIAAW value and the AME atomic mass of ²⁰⁹Bi, not an independent measurement):
  208.9803991.
* Excluded: the round value 209, Ar(Pb) range upper end 207.94, and Ar(Po-209 mass) 208.9824.
* Calculations: oxide capacitance ε_r ε₀ / t for 100 nm of SiO₂ and the threshold shift qN/Cox
  for 10¹¹ Na⁺ cm⁻² (≈ 0.46 V); Hill's network connectivity of Bioglass 45S5,
  (4·46.1 − 2·(24.4 + 26.9 − 3·2.6))/46.1 ≈ 2.11; photon energy at 1310 nm.
-/

namespace WikiPhysics.PhosphosilicateGlass

axiom arBi : ℝ
axiom ciaaw_bismuth : (pm 208.98040 0.00001).mem arBi

theorem bi209_mass_within_error_bar : (pm 208.98040 0.00001).mem (208.9803991 : ℝ) := by
  unfold pm Bar.mem; constructor <;> norm_num

theorem round_209_excluded : ¬ (pm 208.98040 0.00001).mem (209 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨_, h⟩; norm_num at h

theorem lead_excluded : ¬ (pm 208.98040 0.00001).mem (207.94 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨h, _⟩; norm_num at h

theorem po209_excluded : ¬ (pm 208.98040 0.00001).mem (208.9824 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨_, h⟩; norm_num at h

/-- 100 nm SiO₂ (ε_r = 3.9): Cox between 3.45 × 10⁻⁴ and 3.46 × 10⁻⁴ F/m². -/
theorem oxide_capacitance :
    (3.45e-4 : ℝ) < 3.9 * 8.8541878e-12 / 100e-9 ∧ (3.9 : ℝ) * 8.8541878e-12 / 100e-9 < 3.46e-4 := by
  constructor <;> norm_num

/-- 10¹¹ Na⁺ per cm² (10¹⁵ m⁻²) shift the threshold by 0.46–0.47 V. -/
theorem threshold_shift :
    (0.46 : ℝ) < e * 1e15 / (3.9 * 8.8541878e-12 / 100e-9) ∧
      e * 1e15 / (3.9 * 8.8541878e-12 / 100e-9) < (0.47 : ℝ) := by
  unfold e; constructor <;> norm_num

/-- Hill's network connectivity of 45S5 (mol %): between 2.11 and 2.12. -/
theorem bioglass_connectivity :
    (2.11 : ℝ) < (4 * 46.1 - 2 * (24.4 + 26.9 - 3 * 2.6)) / 46.1 ∧
      ((4 : ℝ) * 46.1 - 2 * (24.4 + 26.9 - 3 * 2.6)) / 46.1 < 2.12 := by
  constructor <;> norm_num

/-- Photon energy in the telecom O-band at 1310 nm: between 0.946 and 0.947 eV. -/
theorem o_band_photon :
    (0.946 : ℝ) < h * c / (1310e-9 * e) ∧ h * c / (1310e-9 * e) < (0.947 : ℝ) := by
  unfold h c e; constructor <;> norm_num

end WikiPhysics.PhosphosilicateGlass
