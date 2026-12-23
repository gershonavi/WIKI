import WikiPhysics.Basic

/-!
# Ambient noise level — decibel arithmetic and the reference intensity

* Experimental axiom: molar gas constant, Moldover et al. (1988), R = 8.314471 ± 0.000014.
* Propagated bar: the speed of sound in dry air at 20 °C, c² = 1.4 R T/M, lies in [343.2², 343.3²],
  hence c ∈ [343.2, 343.3] m/s and the intensity of a 20 µPa plane wave, I₀ = p₀²/(ρc) with
  ρ = 1.204 kg/m³, lies in [9.677, 9.681]·10⁻¹³ W/m² (close to the conventional 10⁻¹² W/m²).
  Propagation of the axiom's bar only.
* Decibel arithmetic, proved in exact powers: two equal incoherent sources add 10 log₁₀ 2 ∈ [3.01, 3.02] dB
  (10³⁰¹ ≤ 2¹⁰⁰⁰ ≤ 10³⁰²); a 60 dB total over a 50 dB background leaves a source of
  10 log₁₀(9·10⁵) ∈ [59.5, 59.6] dB (10⁵⁹⁵ ≤ (9·10⁵)¹⁰⁰ ≤ 10⁵⁹⁶).
-/

namespace WikiPhysics.AmbientNoise

def moldoverR : Bar := ⟨8.314471 - 0.000014, 8.314471 + 0.000014⟩

axiom gasConstant : ℝ
axiom moldover_measured : moldoverR.mem gasConstant

theorem sound_speed_sq (R : ℝ) (hR : moldoverR.mem R) :
    (343.2 : ℝ) ^ 2 ≤ 1.4 * R * 293.15 / 0.0289647 ∧
    1.4 * R * 293.15 / 0.0289647 ≤ (343.3 : ℝ) ^ 2 := by
  obtain ⟨h1, h2⟩ := hR
  have h1' : (8.314471 - 0.000014 : ℝ) ≤ R := h1
  have h2' : R ≤ (8.314471 + 0.000014 : ℝ) := h2
  constructor
  · rw [le_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_le_iff₀ (by norm_num)]; nlinarith

theorem speed_from_square (c : ℝ) (hc : 0 < c) (h1 : (343.2 : ℝ) ^ 2 ≤ c ^ 2)
    (h2 : c ^ 2 ≤ (343.3 : ℝ) ^ 2) : 343.2 ≤ c ∧ c ≤ 343.3 := by
  constructor <;> nlinarith

theorem reference_intensity (c : ℝ) (h1 : (343.2 : ℝ) ≤ c) (h2 : c ≤ 343.3) :
    (9.677e-13 : ℝ) ≤ (20e-6) ^ 2 / (1.204 * c) ∧ (20e-6 : ℝ) ^ 2 / (1.204 * c) ≤ 9.681e-13 := by
  have hpos : (0 : ℝ) < 1.204 * c := by nlinarith
  constructor
  · rw [le_div_iff₀ hpos]; nlinarith
  · rw [div_le_iff₀ hpos]; nlinarith

set_option exponentiation.threshold 1200 in
theorem two_sources : (10 : ℕ) ^ 301 ≤ 2 ^ 1000 ∧ (2 : ℕ) ^ 1000 ≤ 10 ^ 302 := by
  constructor <;> norm_num

set_option exponentiation.threshold 1200 in
theorem background_subtraction :
    (1e6 : ℝ) - 1e5 = 9e5 ∧ (10 : ℕ) ^ 595 ≤ 900000 ^ 100 ∧ (900000 : ℕ) ^ 100 ≤ 10 ^ 596 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

end WikiPhysics.AmbientNoise
