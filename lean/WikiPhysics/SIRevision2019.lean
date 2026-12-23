import WikiPhysics.Basic

/-!
# 2019 revision of the SI — exact constants, and μ₀ becoming a measured quantity

* Experimental axiom: the inverse fine-structure constant, α⁻¹ = 137.035999084 ± 0.000000021
  (CODATA 2018).
* Within: with h, e, c exact (2019 SI) and μ₀ = 4π·10⁻⁷ · 1.00000000055 N/A² (CODATA 2018),
  α⁻¹ = 2(h/e²)/(μ₀c) lies in the bar (π is supplied as the hypothesis
  3.14159265358 < p < 3.14159265359). This is a consistency check: CODATA obtains μ₀ from α.
* Excluded: the pre-2019 exact value μ₀ = 4π·10⁻⁷ N/A² gives α⁻¹ > 137.035999105, outside the bar
  (about 3.6 standard deviations) — so μ₀ can no longer be exactly 4π·10⁻⁷.
* Calculations: the photon-frequency form of the kilogram c²/h ≈ 1.3563924897·10⁵⁰ Hz; the
  "kilogram factor" c²/(hΔν_Cs); the von Klitzing constant h/e² ≈ 25812.807 Ω; the Josephson
  constant 2e/h ≈ 483597.848 GHz/V; k·273.16 K; 144 years since 1875; IPK drift 50 µg per century.
-/

namespace WikiPhysics.SIRevision2019

axiom alphaInv : ℝ
axiom codata2018_alphaInv : (pm 137.035999084 0.000000021).mem alphaInv

/-- α⁻¹ = 2·(h/e²)/(4π·10⁻⁷·r·c), with r the CODATA ratio μ₀/(4π·10⁻⁷). -/
noncomputable def alphaInvFrom (p r : ℝ) : ℝ :=
  2 * (6.62607015e-34 / 1.602176634e-19 ^ 2) / (4 * p * 1e-7 * r * 299792458)

theorem mu0_within_error_bar (p : ℝ) (hp : 3.14159265358 < p ∧ p < 3.14159265359) :
    (pm 137.035999084 0.000000021).mem (alphaInvFrom p 1.00000000055) := by
  unfold pm Bar.mem alphaInvFrom
  obtain ⟨h1, h2⟩ := hp
  have hpos : (0:ℝ) < 4 * p * 1e-7 * 1.00000000055 * 299792458 := by nlinarith
  constructor
  · rw [le_div_iff₀ hpos]; nlinarith
  · rw [div_le_iff₀ hpos]; nlinarith

/-- With the old exact μ₀ (r = 1), α⁻¹ exceeds the upper end of the bar. -/
theorem old_mu0_too_large (p : ℝ) (hp : 3.14159265358 < p ∧ p < 3.14159265359) :
    137.035999105 < alphaInvFrom p 1 := by
  unfold alphaInvFrom
  obtain ⟨h1, h2⟩ := hp
  have hpos : (0:ℝ) < 4 * p * 1e-7 * 1 * 299792458 := by nlinarith
  rw [lt_div_iff₀ hpos]; nlinarith

theorem old_mu0_excluded (p : ℝ) (hp : 3.14159265358 < p ∧ p < 3.14159265359) :
    ¬ (pm 137.035999084 0.000000021).mem (alphaInvFrom p 1) := by
  have h := old_mu0_too_large p hp
  unfold pm Bar.mem; rintro ⟨_, h'⟩; linarith

/-- The kilogram as photons: c²/h lies between 1.3563924896·10⁵⁰ and 1.3563924897·10⁵⁰ Hz. -/
theorem photon_kilogram :
    (1.3563924896e50 : ℝ) < 299792458 ^ 2 / 6.62607015e-34 ∧
    (299792458 ^ 2 / 6.62607015e-34 : ℝ) < 1.3563924897e50 := by
  constructor <;> norm_num

/-- 1 kg = [c²/(hΔν)]·(hΔν/c²): the numerical factor is 1.47552139…·10⁴⁰. -/
theorem kilogram_factor :
    (1.4755213e40 : ℝ) < 299792458 ^ 2 / (6.62607015e-34 * 9192631770) ∧
    (299792458 ^ 2 / (6.62607015e-34 * 9192631770) : ℝ) < 1.4755214e40 := by
  constructor <;> norm_num

/-- von Klitzing constant h/e² between 25812.807 and 25812.808 Ω (now exact). -/
theorem von_klitzing :
    (25812.807 : ℝ) < 6.62607015e-34 / 1.602176634e-19 ^ 2 ∧
    (6.62607015e-34 / 1.602176634e-19 ^ 2 : ℝ) < 25812.808 := by
  constructor <;> norm_num

/-- Josephson constant 2e/h between 483597.848·10⁹ and 483597.849·10⁹ Hz/V. -/
theorem josephson :
    (483597.848e9 : ℝ) < 2 * 1.602176634e-19 / 6.62607015e-34 ∧
    (2 * 1.602176634e-19 / 6.62607015e-34 : ℝ) < 483597.849e9 := by
  constructor <;> norm_num

/-- Thermal energy at the triple point of water: k · 273.16 K = 3.7713808084·10⁻²¹ J. -/
theorem triple_point_energy : (1.380649e-23 : ℝ) * 273.16 = 3.7713808084e-21 := by norm_num

/-- 20 May 2019 is the 144th anniversary of the Metre Convention (20 May 1875). -/
theorem anniversary : (2019 : ℕ) - 1875 = 144 := by norm_num

/-- 50 µg per century is 0.5 µg per year, i.e. 5·10⁻¹⁰ kg/year, not 2·10⁻⁸ kg/year. -/
theorem ipk_drift : (50e-9 : ℝ) / 100 = 5e-10 := by norm_num

end WikiPhysics.SIRevision2019
