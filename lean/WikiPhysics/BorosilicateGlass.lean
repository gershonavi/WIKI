import WikiPhysics.Basic

/-!
# Borosilicate glass (זכוכית בורוסיליקטית)

**No experimental axiom.** The material constants used in the article (expansion
coefficients, Young's moduli, Poisson ratios, a common practical strength of 40 MPa,
BK7 refractive indices, specific heat) are typical handbook / datasheet values, quoted
approximately and from memory; the article uses them for illustrative estimates, not for a
comparison of a theory with one measurement.

Checked here:
* `thermal_stress`: a plate held at fixed in-plane size (biaxial constraint) has zero total
  strain `σ(1−ν)/E − αΔT = 0` exactly when `σ = EαΔT/(1−ν)`;
* `shock_boro`, `shock_soda`: the thermal-shock parameter `R = σ_f(1−ν)/(Eα)` is in
  (151, 152) K for borosilicate (E = 64 GPa, α = 3.3e-6 /K, ν = 0.20) and in (48, 49) K for
  soda-lime glass (E = 72 GPa, α = 9.0e-6 /K, ν = 0.22), both with σ_f = 40 MPa;
  `shock_ratio`: the ratio exceeds 3;
* `stress_example`: a 100 K step on borosilicate gives `σ ∈ (26.3, 26.5)` MPa;
* `expansion_tube`: a 1 m tube heated by 100 K grows 0.33 mm (borosilicate) and 0.90 mm
  (soda-lime);
* `fahrenheit_difference`: temperature *differences* of 330 °F and 100 °F are
  `(183.3, 183.4)` K and `(55.5, 55.6)` K;
* `mole_fractions`: the oxide mole fractions of 80.6 / 13.0 / 4.0 / 2.3 wt % SiO₂ / B₂O₃ /
  Na₂O / Al₂O₃ (molar masses 60.08, 69.62, 61.98, 101.96 g/mol): SiO₂ in (0.830, 0.831),
  B₂O₃ in (0.115, 0.116), and the ratio R = Na₂O/B₂O₃ in (0.345, 0.346);
* `abbe_bk7`: `(1.5168 − 1)/(1.52238 − 1.51432) ∈ (64.1, 64.2)`;
* `fresnel_bk7`: normal-incidence reflectance `((n−1)/(n+1))²` at n = 1.5168 lies in
  (0.0421, 0.0422);
* `beaker_heat`: 500 g × 0.83 J/(g K) × 80 K = 33 200 J.
-/

namespace WikiPhysics.BorosilicateGlass

noncomputable section

theorem thermal_stress (σ E α ΔT ν : ℝ) (hE : E ≠ 0) (hν : 1 - ν ≠ 0) :
    σ * (1 - ν) / E - α * ΔT = 0 ↔ σ = E * α * ΔT / (1 - ν) := by
  constructor
  · intro h
    have h1 : σ * (1 - ν) / E = α * ΔT := by linarith
    rw [div_eq_iff hE] at h1
    rw [eq_div_iff hν]
    linarith
  · intro h
    rw [h]
    first | (field_simp; ring) | field_simp

/-- Thermal-shock parameter `R = σ_f (1 − ν)/(E α)` in kelvin. -/
def shockR (σf ν E α : ℝ) : ℝ := σf * (1 - ν) / (E * α)

theorem shock_boro : (151 : ℝ) < shockR 40e6 0.20 64e9 3.3e-6 ∧ shockR 40e6 0.20 64e9 3.3e-6 < 152 := by
  unfold shockR; norm_num

theorem shock_soda : (48 : ℝ) < shockR 40e6 0.22 72e9 9.0e-6 ∧ shockR 40e6 0.22 72e9 9.0e-6 < 49 := by
  unfold shockR; norm_num

theorem shock_ratio : 3 * shockR 40e6 0.22 72e9 9.0e-6 < shockR 40e6 0.20 64e9 3.3e-6 := by
  unfold shockR; norm_num

theorem stress_example : (26.3e6 : ℝ) < 64e9 * 3.3e-6 * 100 / (1 - 0.20) ∧
    (64e9 : ℝ) * 3.3e-6 * 100 / (1 - 0.20) < 26.5e6 := by
  norm_num

theorem expansion_tube : (3.3e-6 : ℝ) * 1000 * 100 = 0.33 ∧ (9.0e-6 : ℝ) * 1000 * 100 = 0.9 := by
  norm_num

theorem fahrenheit_difference : (183.3 : ℝ) < 330 * 5 / 9 ∧ (330 : ℝ) * 5 / 9 < 183.4 ∧
    (55.5 : ℝ) < 100 * 5 / 9 ∧ (100 : ℝ) * 5 / 9 < 55.6 := by
  norm_num

def nSi : ℝ := 80.6 / 60.08
def nB : ℝ := 13.0 / 69.62
def nNa : ℝ := 4.0 / 61.98
def nAl : ℝ := 2.3 / 101.96

theorem mole_fractions :
    (0.830 : ℝ) < nSi / (nSi + nB + nNa + nAl) ∧ nSi / (nSi + nB + nNa + nAl) < 0.831 ∧
    (0.115 : ℝ) < nB / (nSi + nB + nNa + nAl) ∧ nB / (nSi + nB + nNa + nAl) < 0.116 ∧
    (0.345 : ℝ) < nNa / nB ∧ nNa / nB < 0.346 := by
  unfold nSi nB nNa nAl; norm_num

theorem abbe_bk7 : (64.1 : ℝ) < (1.5168 - 1) / (1.52238 - 1.51432) ∧
    ((1.5168 : ℝ) - 1) / (1.52238 - 1.51432) < 64.2 := by
  norm_num

theorem fresnel_bk7 : (0.0421 : ℝ) < ((1.5168 - 1) / (1.5168 + 1)) ^ 2 ∧
    (((1.5168 : ℝ) - 1) / (1.5168 + 1)) ^ 2 < 0.0422 := by
  norm_num

theorem beaker_heat : (500 : ℝ) * 0.83 * 80 = 33200 := by norm_num

end

end WikiPhysics.BorosilicateGlass
