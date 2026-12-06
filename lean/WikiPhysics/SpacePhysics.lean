import WikiPhysics.Basic

/-!
# Space physics — worked numbers

* the electron mass from spectroscopy, m_e = 2hR∞/(cα²), against CODATA 2022; m_p/1836 is excluded;
* plasma frequency f_p = (1/2π)√(ne²/ε₀m_e) ≈ 8.98 √n Hz: ionosphere (n = 10¹² m⁻³) ≈ 9 MHz;
* electron gyrofrequency e/(2πm_e) ≈ 28 GHz per tesla: 30 μT at the surface → 840 kHz;
* Debye length in the solar wind (≈ 10 m) and the ionosphere (≈ 2 mm);
* gyroradius of a 1 keV proton in 5 nT (≈ 900 km) and the Alfvén speed (≈ 49 km/s);
* Chapman–Ferraro stand-off r⁶ = 2B₀²/(μ₀ρv²) → ≈ 10.2 R_E.
-/

namespace WikiPhysics.SpacePhysics

/-- Rydberg constant (m⁻¹) and fine-structure constant (CODATA 2022 central values). -/
def Ryd : ℝ := 10973731.568157
def alpha : ℝ := 7.2973525643e-3

/-- Electron mass in units of 10⁻³¹ kg from m_e = 2hR∞/(cα²). -/
noncomputable def meRydberg : ℝ := 2 * h * Ryd / (c * alpha ^ 2) * 1e31

/-- CODATA 2022: m_e = 9.1093837139(28) × 10⁻³¹ kg. -/
axiom me : ℝ
axiom me_measured : (pm 9.1093837139 0.0000000028).mem me

theorem rydberg_within_error_bar : (pm 9.1093837139 0.0000000028).mem meRydberg := by
  unfold meRydberg h Ryd c alpha; constructor <;> norm_num

/-- The "electron = proton / 1836" estimate: 16.7262192/1836 × 10 ∈ (9.110, 9.111): excluded. -/
theorem proton_over_1836_excluded : ¬ (pm 9.1093837139 0.0000000028).mem (16.7262192 / 1836 * 10) := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

/-- e²/(ε₀ m_e) ∈ (3182, 3183) s⁻²·m³ (so f_p = √(that · n)/2π ≈ 8.98 √n). -/
theorem plasma_coefficient : (3182 : ℝ) < e ^ 2 / (8.8541878188e-12 * 9.1093837139e-31) ∧
    e ^ 2 / (8.8541878188e-12 * 9.1093837139e-31) < 3183 := by
  unfold e; constructor <;> norm_num

/-- Ionosphere, n = 10¹² m⁻³: ω_p² = 3.1826 × 10¹⁵; with (2π × 8.97 MHz)² < ω_p² < (2π × 8.99 MHz)². -/
theorem ionosphere_fp : (2 * Real.pi * 8.97e6) ^ 2 < 3182.6e12 ∧ (3182.6e12 : ℝ) < (2 * Real.pi * 8.99e6) ^ 2 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hsq1 : Real.pi ^ 2 < 3.1416 ^ 2 := by nlinarith
  have hsq2 : (3.1415 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith
  constructor <;> nlinarith

/-- Electron gyrofrequency per tesla: e/(2π m_e) with π ∈ (3.1415, 3.1416): ∈ (27.99, 28.00) GHz. -/
theorem gyro_per_tesla : (27.99e9 : ℝ) < e / (2 * Real.pi * 9.1093837139e-31) ∧
    e / (2 * Real.pi * 9.1093837139e-31) < (28.00e9 : ℝ) := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hpos : (0 : ℝ) < 2 * Real.pi * 9.1093837139e-31 := by positivity
  unfold e
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

/-- Debye length² = ε₀ k T / (n e²): solar wind (n = 5 × 10⁶, T = 10⁵ K) ∈ (95, 96) m²,
ionosphere (n = 10¹², T = 1000 K) ∈ (4.7, 4.8) × 10⁻⁶ m². -/
theorem debye_sq :
    (95 : ℝ) < 8.8541878188e-12 * kB * 1e5 / (5e6 * e ^ 2) ∧ 8.8541878188e-12 * kB * 1e5 / (5e6 * e ^ 2) < (96 : ℝ) ∧
    (4.7e-6 : ℝ) < 8.8541878188e-12 * kB * 1000 / (1e12 * e ^ 2) ∧ 8.8541878188e-12 * kB * 1000 / (1e12 * e ^ 2) < (4.8e-6 : ℝ) := by
  unfold kB e; refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- 1 keV proton: v² = 2 × 1000 e / m_p ∈ (1.915, 1.916) × 10¹¹ m²/s² (v ≈ 438 km/s). -/
theorem proton_speed_sq : (1.915e11 : ℝ) < 2 * 1000 * e / 1.67262192e-27 ∧ 2 * 1000 * e / 1.67262192e-27 < (1.916e11 : ℝ) := by
  unfold e; constructor <;> norm_num

/-- … and its gyroradius m_p v / (e B) in 5 nT, with v ∈ (437 600, 437 800) m/s: ∈ (913, 915) km. -/
theorem proton_gyroradius (v : ℝ) (h1 : 437600 < v) (h2 : v < 437800) :
    (913e3 : ℝ) < 1.67262192e-27 * v / (e * 5e-9) ∧ 1.67262192e-27 * v / (e * 5e-9) < (915e3 : ℝ) := by
  unfold e
  have hpos : (0 : ℝ) < 1.602176634e-19 * 5e-9 := by norm_num
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

/-- Chapman–Ferraro: r⁶ = 2B₀²/(μ₀ ρ v²) with B₀ = 31 μT, n = 5 cm⁻³, v = 400 km/s, μ₀ = 4π × 10⁻⁷:
10.2⁶ < r⁶ < 10.3⁶, i.e. the magnetopause at ≈ 10.2 Earth radii. -/
theorem standoff : (10.2 : ℝ) ^ 6 < 2 * (3.1e-5) ^ 2 / (4 * Real.pi * 1e-7 * (5e6 * 1.67262192e-27) * (4e5) ^ 2) ∧
    2 * (3.1e-5 : ℝ) ^ 2 / (4 * Real.pi * 1e-7 * (5e6 * 1.67262192e-27) * (4e5) ^ 2) < 10.3 ^ 6 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hpos : (0 : ℝ) < 4 * Real.pi * 1e-7 * (5e6 * 1.67262192e-27) * (4e5) ^ 2 := by positivity
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

end WikiPhysics.SpacePhysics
