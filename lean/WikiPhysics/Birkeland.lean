import WikiPhysics.Basic

/-!
# Kristian Birkeland — field-aligned currents from Ampère's law (consistency check)

* Experimental axiom (published range, no ±): total auroral field-aligned current "from about 10⁶ to 10⁷ A"
  (Potemra, Johns Hopkins APL Tech. Digest 1, 228 (1980), from the Triad statistics of Iijima & Potemra).
* Theory: across a current sheet ΔB = μ₀K, so I = (ΔB/μ₀) L; with ΔB = 100–300 nT along the auroral oval
  (L = 17,605 km) I = 1.40–4.20 MA — inside.
* Excluded: Chapman's picture without field-aligned currents (I = 0).
* Worked numbers: gyroradius of a 10 keV electron in 50 μT (6.74 m), the coilgun energy ratio.
-/

namespace WikiPhysics.Birkeland

axiom Itotal : ℝ
axiom Itotal_measured : (⟨1e6, 1e7⟩ : Bar).mem Itotal

theorem ampere_within_range (dB : ℝ) (h1 : 1e-7 ≤ dB) (h2 : dB ≤ 3e-7) :
    (⟨1e6, 1e7⟩ : Bar).mem (dB / (4 * Real.pi * 1e-7) * 1.7605e7) := by
  have p1 := Real.pi_gt_d2; have p2 := Real.pi_lt_d2
  have hp : 0 < 4 * Real.pi * 1e-7 := by positivity
  constructor
  · change (1e6:ℝ) ≤ _
    rw [div_mul_eq_mul_div, le_div_iff₀ hp]; nlinarith
  · change _ ≤ (1e7:ℝ)
    rw [div_mul_eq_mul_div, div_le_iff₀ hp]; nlinarith

theorem no_field_aligned_current_excluded : ¬ (⟨1e6, 1e7⟩ : Bar).mem 0 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

/-- r = m v/(eB) for v = 5.931 × 10⁷ m/s, B = 50 μT. -/
theorem gyroradius : (6.74 : ℝ) < 9.10938e-31 * 5.931e7 / (1.602177e-19 * 5e-5) ∧
    (9.10938e-31 * 5.931e7 / (1.602177e-19 * 5e-5) : ℝ) < 6.75 := by
  constructor <;> norm_num

/-- Kinetic energy scales as v²: 600 m/s needs 36 times the energy of 100 m/s. -/
theorem coilgun : (1 / 2 * 10 * 600 ^ 2 : ℝ) / (1 / 2 * 10 * 100 ^ 2) = 36 := by norm_num

end WikiPhysics.Birkeland
