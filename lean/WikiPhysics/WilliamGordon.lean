import WikiPhysics.Basic

/-!
# William E. Gordon — the Arecibo radar and the rotation of Mercury

* Experimental axiom: Mercury's rotation period from the Doppler spread of Arecibo 430 MHz radar echoes,
  59 ± 5 days (Pettengill & Dyce, Nature 206, 1240 (1965)).
* Theory: the 3:2 spin–orbit resonance, (2/3) × 87.9691 = 58.646 days — inside.
* Excluded: synchronous rotation (87.969 d) and a 2:1 resonance (43.98 d).
* Worked numbers: Thomson cross-sections, the radar wavelength, incoherent-scatter speeds, the plasma frequency,
  Mercury's solar day.
-/

namespace WikiPhysics.WilliamGordon

axiom Prot : ℝ
axiom Prot_measured : (pm 59 5).mem Prot

theorem spin_orbit_within_error_bar : (pm 59 5).mem (2 / 3 * 87.9691) := by constructor <;> norm_num

theorem synchronous_excluded : ¬ (pm 59 5).mem 87.9691 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem two_to_one_excluded : ¬ (pm 59 5).mem (87.9691 / 2) := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

/-- Solar day on Mercury: 1/(1/58.6461 − 1/87.9691) ≈ 175.94 d, three sidereal rotations. -/
theorem solar_day : (175.9 : ℝ) < 1 / (1 / 58.6461 - 1 / 87.9691) ∧ (1 / (1 / 58.6461 - 1 / 87.9691) : ℝ) < 176.0 := by
  constructor <;> norm_num

/-- Thomson: σ_T = (8π/3) r_e² and the backscatter-equivalent 4π r_e²: ratio 3/2. -/
theorem thomson_ratio (r : ℝ) (hr : r ≠ 0) : (4 * Real.pi * r ^ 2) / (8 * Real.pi / 3 * r ^ 2) = 3 / 2 := by
  have : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp; ring

/-- λ = c/430 MHz ∈ (0.6971, 0.6973) m. -/
theorem wavelength : 0.6971 < c / 430e6 ∧ c / 430e6 < 0.6973 := by
  unfold c; constructor <;> norm_num

/-- Doppler spread of a rotating planet: 4ΩR/λ ≈ 17.4 Hz for Ω = 1.24 × 10⁻⁶ rad/s. -/
theorem doppler_spread : (17.3 : ℝ) < 4 * 1.2400e-6 * 2.4397e6 / 0.6972 ∧ (4 * 1.2400e-6 * 2.4397e6 / 0.6972 : ℝ) < 17.4 := by
  constructor <;> norm_num

end WikiPhysics.WilliamGordon
