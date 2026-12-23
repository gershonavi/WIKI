import WikiPhysics.Basic

/-!
# Absorption cross section — thermal neutrons in gold, ozone, and unit conversions

* Experimental axiom: thermal-neutron (2200 m/s) capture cross section of ¹⁹⁷Au,
  σ = 98.65 ± 0.09 b (IAEA neutron cross-section standards); 1 b = 10⁻²⁴ cm².
* Within: with n = ρN_A/M for gold (ρ = 19.32 g/cm³, M = 196.966570 g/mol) the macroscopic cross
  section Σ = nσ lies in [5.8219, 5.8326] cm⁻¹, and the optical thickness of a 0.1 mm foil,
  Σ·0.01 cm, lies in [0.058219, 0.058326]. These propagate the bar; ρ and M are taken as given.
* Excluded: the geometric area of the gold nucleus, π(1.2 fm·A^{1/3})² ≈ 1.53 b (A^{1/3} and π as
  hypotheses) — the capture cross section is about 64 times larger, so σ is not a physical size.
* Calculations: 300 Dobson units of ozone with σ ≈ 1.1·10⁻¹⁷ cm² at 254 nm give optical depth
  ≈ 88.7; a molar absorptivity of 10⁵ L mol⁻¹ cm⁻¹ corresponds to σ = ln10·10³·ε/N_A ≈
  3.82·10⁻¹⁶ cm² (ln 10 as a hypothesis).
-/

namespace WikiPhysics.AbsorptionCrossSection

axiom sigmaAu : ℝ
axiom iaea_standard : (pm 98.65 0.09).mem sigmaAu

noncomputable def nGold : ℝ := 19.32 * 6.02214076e23 / 196.966570

theorem nGold_bounds : 5.90698e22 ≤ nGold ∧ nGold ≤ 5.90699e22 := by
  unfold nGold; constructor
  · rw [le_div_iff₀ (by norm_num)]; norm_num
  · rw [div_le_iff₀ (by norm_num)]; norm_num

theorem macroscopic_within_error_bar (s : ℝ) (hs : (pm 98.65 0.09).mem s) :
    5.8219 ≤ nGold * s * 1e-24 ∧ nGold * s * 1e-24 ≤ 5.8326 := by
  unfold pm Bar.mem at hs; obtain ⟨h1, h2⟩ := hs
  obtain ⟨n1, n2⟩ := nGold_bounds
  constructor <;> nlinarith

theorem foil_optical_thickness (s : ℝ) (hs : (pm 98.65 0.09).mem s) :
    0.058219 ≤ nGold * s * 1e-24 * 0.01 ∧ nGold * s * 1e-24 * 0.01 ≤ 0.058326 := by
  obtain ⟨h1, h2⟩ := macroscopic_within_error_bar s hs
  constructor <;> linarith

/-- Geometric nuclear area for A = 197: with 5.818 < A^{1/3} < 5.819 and π < 3.1416 it is below 1.54 b
(1 b = 100 fm²), far outside the measured bar. -/
theorem geometric_area_excluded (p r : ℝ) (hp : 3.14159 < p ∧ p < 3.1416) (hr : 5.818 < r ∧ r < 5.819) :
    ¬ (pm 98.65 0.09).mem (p * (1.2 * r) ^ 2 / 100) := by
  unfold pm Bar.mem; rintro ⟨h, _⟩
  obtain ⟨h1, h2⟩ := hp; obtain ⟨h3, h4⟩ := hr
  have hr2 : r ^ 2 < 33.87 := by nlinarith
  have hpr : p * r ^ 2 < 3.1416 * 33.87 :=
    mul_lt_mul'' h2 hr2 (by linarith) (by positivity)
  have : p * (1.2 * r) ^ 2 / 100 < 1.54 := by
    rw [div_lt_iff₀ (by norm_num)]; nlinarith
  linarith

theorem cube_root_197 : (5.818 : ℝ) ^ 3 < 197 ∧ (197 : ℝ) < 5.819 ^ 3 := by
  constructor <;> norm_num

/-- 300 DU = 300 · 2.687·10¹⁶ molecules/cm²; optical depth with σ = 1.1·10⁻¹⁷ cm². -/
theorem ozone_optical_depth : (300 : ℝ) * 2.687e16 * 1.1e-17 = 88.671 := by norm_num

theorem molar_to_cross_section (L : ℝ) (hL : 2.302585 < L ∧ L < 2.302586) :
    3.8235e-16 ≤ L * 1e3 * 1e5 / 6.02214076e23 ∧ L * 1e3 * 1e5 / 6.02214076e23 ≤ 3.8236e-16 := by
  obtain ⟨h1, h2⟩ := hL
  constructor
  · rw [le_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_le_iff₀ (by norm_num)]; nlinarith

end WikiPhysics.AbsorptionCrossSection
