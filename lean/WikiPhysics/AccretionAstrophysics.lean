import WikiPhysics.Basic

/-!
# Accretion (astrophysics) — energy released per kilogram, a T Tauri star, a black hole

* Experimental axiom: Earth's gravitational parameter (IERS Conventions 2010):
  GM⊕ = (3.986004418 ± 0.000000008)·10¹⁴ m³ s⁻².
* Within: the energy released when 1 kg falls from far away onto Earth's equator
  (R = 6 378 136.6 m), GM/R, lies in [62.4947, 62.4949] MJ/kg; for Earth assembled as a uniform
  sphere the average released energy per kilogram, (3/5)GM/R, lies in [37.4968, 37.4970] MJ/kg —
  enough to heat rock (≈ 1 kJ kg⁻¹ K⁻¹) by more than 30 000 K, which is why accretion left the
  young Earth molten. These propagate the IERS bar; R is taken as given.
* Excluded: using v_esc² = 2GM/R (≈ 125 MJ/kg) as the energy released per kilogram.
* Calculations: accretion luminosity L = GMṀ/R of a T Tauri star (M = 0.5 M⊙, R = 2 R⊙,
  Ṁ = 10⁻⁸ M⊙/yr) ≈ 3.0·10²⁵ W; radiative efficiency of a disc around a Schwarzschild black hole,
  1 − √(8/9), between 0.0571 and 0.0573 (eight times hydrogen fusion's 0.007).
-/

namespace WikiPhysics.AccretionAstrophysics

axiom gmEarth : ℝ
axiom iers2010 : (pm 3.986004418e14 0.000000008e14).mem gmEarth

theorem specific_energy_within_error_bar (g : ℝ) (hg : (pm 3.986004418e14 0.000000008e14).mem g) :
    62.4947e6 ≤ g / 6378136.6 ∧ g / 6378136.6 ≤ 62.4949e6 := by
  unfold pm Bar.mem at hg; obtain ⟨h1, h2⟩ := hg
  constructor
  · rw [le_div_iff₀ (by norm_num)]; linarith
  · rw [div_le_iff₀ (by norm_num)]; linarith

theorem uniform_sphere (g : ℝ) (hg : (pm 3.986004418e14 0.000000008e14).mem g) :
    37.4968e6 ≤ 3 / 5 * (g / 6378136.6) ∧ 3 / 5 * (g / 6378136.6) ≤ 37.4970e6 := by
  obtain ⟨h1, h2⟩ := specific_energy_within_error_bar g hg
  constructor <;> linarith

theorem heating_over_30000_K (g : ℝ) (hg : (pm 3.986004418e14 0.000000008e14).mem g) :
    30000 < 3 / 5 * (g / 6378136.6) / 1000 := by
  obtain ⟨h1, _⟩ := uniform_sphere g hg
  rw [lt_div_iff₀ (by norm_num)]; linarith

theorem escape_speed_squared_excluded (g : ℝ) (hg : (pm 3.986004418e14 0.000000008e14).mem g) :
    ¬ (62.4947e6 ≤ 2 * g / 6378136.6 ∧ 2 * g / 6378136.6 ≤ 62.4949e6) := by
  rintro ⟨_, h⟩
  obtain ⟨h1, _⟩ := specific_energy_within_error_bar g hg
  have : 2 * g / 6378136.6 = 2 * (g / 6378136.6) := by ring
  rw [this] at h; linarith

theorem t_tauri_luminosity :
    (3.00e25 : ℝ) ≤ 0.5 * 1.32712440041e20 * (1e-8 * 1.98847e30 / 3.15576e7) / (2 * 6.957e8) ∧
      0.5 * 1.32712440041e20 * (1e-8 * 1.98847e30 / 3.15576e7) / (2 * 6.957e8) ≤ (3.01e25 : ℝ) := by
  constructor
  · rw [le_div_iff₀ (by norm_num)]; norm_num
  · rw [div_le_iff₀ (by norm_num)]; norm_num

theorem schwarzschild_efficiency : 0.0571 < 1 - Real.sqrt (8 / 9) ∧ 1 - Real.sqrt (8 / 9) < 0.0573 := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 8 / 9 by norm_num)
  have h0 := Real.sqrt_nonneg (8 / 9 : ℝ)
  constructor <;> nlinarith

end WikiPhysics.AccretionAstrophysics
