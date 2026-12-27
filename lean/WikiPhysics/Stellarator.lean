import WikiPhysics.Basic

/-!
# Stellarator — סטלרטור

Checks of the derivations and worked numbers in the article.

* `field_1_over_R` (with K = μ₀NI): Ampère's law for N turns carrying I around a torus gives B = μ₀NI/(2πR), so
  B(R₁)/B(R₂) = R₂/R₁ (the field is stronger on the inside).
* `drift_thermal_average`: the combined grad-B and curvature drift (m/(qBR))(v∥² + v⊥²/2), averaged
  over a Maxwellian (⟨v∥²⟩ = T/m, ⟨v⊥²⟩ = 2T/m), is 2T/(qBR).
* `drift_example`: for T = 1 keV, B = 2.5 T, R = 5.5 m, v_d = 2000/13.75 ≈ 145.5 m/s, and the
  drift crosses a = 0.55 m in about 3.8 ms.
* `bohm_example`: D_B = T/(16B) = 25 m²/s for 1 keV and 2.5 T; a²/D_B = 12.1 ms.
* `larmor_deuteron`: ρ = √(2mT)/(eB) for a 1 keV deuteron in 2.5 T is between 2.58 and 2.59 mm.
* `ev_to_kelvin`: e/k_B = 11604.518… K per eV (exact SI constants); 400 eV is 4.64 million K and
  50 million K is about 4.31 keV.
* `trapped_fraction`: a ±5 % modulation of |B| (B_min/B_max = 0.95/1.05) traps √(1 − B_min/B_max)
  ≈ 30.9 % of an isotropic distribution.
* `transform_figure8`: a rotational transform of 135° per toroidal transit is ι = 0.375.

No experimental axiom: the device parameters (B, R, a, T) are illustrative values of the size of
Wendelstein 7-X, quoted approximately; the deuteron mass is the CODATA value written as a
definition with its quoted digits.
-/

namespace WikiPhysics.Stellarator

open Real

/-- With K = μ₀NI ≠ 0. -/
theorem field_1_over_R (K R1 R2 : ℝ) (h1 : R1 ≠ 0) (h2 : R2 ≠ 0) (hK : K ≠ 0) :
    (K / (2 * Real.pi * R1)) / (K / (2 * Real.pi * R2)) = R2 / R1 := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  first | (field_simp; ring) | field_simp

theorem drift_thermal_average (m q B R T : ℝ) (hm : m ≠ 0) (hq : q ≠ 0) (hB : B ≠ 0) (hR : R ≠ 0) :
    m / (q * B * R) * (T / m + (2 * T / m) / 2) = 2 * T / (q * B * R) := by
  first | (field_simp; ring) | field_simp

/-- With T in eV and q = e, 2T/(BR) in m/s. -/
theorem drift_example :
    (145.4 : ℝ) < 2 * 1000 / (2.5 * 5.5) ∧ (2 : ℝ) * 1000 / (2.5 * 5.5) < 145.5 ∧
      (3.78e-3 : ℝ) < 0.55 / (2 * 1000 / (2.5 * 5.5)) ∧
      (0.55 : ℝ) / (2 * 1000 / (2.5 * 5.5)) < 3.79e-3 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem bohm_example : (1000 : ℝ) / (16 * 2.5) = 25 ∧ (0.55 : ℝ) ^ 2 / 25 = 0.0121 := by
  constructor <;> norm_num

/-- Deuteron mass (CODATA 2018 digits), kg. -/
def m_d : ℝ := 3.3435837768e-27

theorem larmor_deuteron :
    (2.58e-3 : ℝ) < Real.sqrt (2 * m_d * (1000 * e)) / (e * 2.5) ∧
      Real.sqrt (2 * m_d * (1000 * e)) / (e * 2.5) < (2.59e-3 : ℝ) := by
  have lo : (1.0335e-21 : ℝ) < Real.sqrt (2 * m_d * (1000 * e)) := by
    rw [Real.lt_sqrt (by norm_num)]; unfold m_d e; norm_num
  have hi : Real.sqrt (2 * m_d * (1000 * e)) < (1.0373e-21 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; unfold m_d e; norm_num
  have hd : (0 : ℝ) < e * 2.5 := by unfold e; norm_num
  set s := Real.sqrt (2 * m_d * (1000 * e)) with hs
  have he : e = 1.602176634e-19 := rfl
  constructor
  · rw [lt_div_iff₀ hd, he]; linarith
  · rw [div_lt_iff₀ hd, he]; linarith

theorem ev_to_kelvin :
    (11604.51 : ℝ) < e / kB ∧ e / kB < (11604.52 : ℝ) ∧
      (4.64e6 : ℝ) < 400 * (e / kB) ∧ (4.31e3 : ℝ) > 50e6 * (kB / e) ∧
      (4.30e3 : ℝ) < 50e6 * (kB / e) := by
  unfold e kB
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem trapped_fraction :
    (0.308 : ℝ) < Real.sqrt (1 - 0.95 / 1.05) ∧ Real.sqrt (1 - 0.95 / 1.05) < (0.309 : ℝ) := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem transform_figure8 : (135 : ℝ) / 360 = 0.375 := by norm_num

end WikiPhysics.Stellarator
