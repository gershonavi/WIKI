import WikiPhysics.Basic

/-!
# Superfluid helium-4 — worked numbers

* the quantum of circulation κ = h/m₄ with m₄ = 4.002602 u: 9.969 × 10⁻⁸ m²/s;
  Vinen (1961) measured stable circulations equal to h/m with about 3 % accuracy:
  κ = h/m₄ lies in the bar; a quantum h/(2m₄) (pairs, as in ³He) or h/m₃ is excluded;
* vortex density in a rotating bucket, n = 2Ω/κ ≈ 2.0 × 10⁷ m⁻² at Ω = 1 rad/s;
* fountain pressure at T_λ, 0.692 bar, equals a He II column of 48.6 m (ρ = 145 kg/m³),
  not 56 m (which uses the He I density 125 kg/m³);
* Landau critical velocity Δ/p₀ with Δ/k_B = 8.62 K, k₀ = 1.92 Å⁻¹: 58.8 m/s;
* low-temperature second sound c/√3 with c = 238.3 m/s: 137.6 m/s;
* ideal Bose gas at the He II density would condense at 3.14 K (measured T_λ = 2.18 K);
  at T_λ, nλ³ ≈ 4.5 > ζ(3/2) ≈ 2.612.
-/

namespace WikiPhysics.SuperfluidHelium4

/-- Mass of a ⁴He atom, kg. -/
noncomputable def m4 : ℝ := 4.002602 * 1.66053906892e-27

theorem kappa_value : (9.969e-8 : ℝ) < h / m4 ∧ h / m4 < 9.970e-8 := by
  unfold h m4; constructor <;> norm_num

/-- Vinen (1961): stable circulation h/m to about 3 %. -/
axiom kappa_exp : ℝ
axiom kappa_measured : (pm 9.97e-8 0.30e-8).mem kappa_exp

theorem onsager_feynman_within_error_bar : (pm 9.97e-8 0.30e-8).mem (h / m4) := by
  unfold h m4; constructor <;> norm_num

theorem pair_quantum_excluded : ¬ (pm 9.97e-8 0.30e-8).mem (h / (2 * m4)) := by
  unfold h m4; rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem helium3_mass_excluded : ¬ (pm 9.97e-8 0.30e-8).mem (h / (3.0160293 * 1.66053906892e-27)) := by
  unfold h; rintro ⟨h1, h2⟩; revert h1 h2; norm_num

/-- Vortex density 2Ω/κ at Ω = 1 rad/s: (2.006, 2.007) × 10⁷ per m². -/
theorem vortex_density : (2.006e7 : ℝ) < 2 / (h / m4) ∧ 2 / (h / m4) < 2.007e7 := by
  unfold h m4; constructor <;> norm_num

/-- Fountain column: 0.692 bar / (145 · 9.81) ∈ (48.6, 48.7) m; with 125 kg/m³ and 9.8: (56.4, 56.5) m. -/
theorem fountain_column : (48.6 : ℝ) < 0.692e5 / (145 * 9.81) ∧ (0.692e5 : ℝ) / (145 * 9.81) < 48.7 ∧
    (56.4 : ℝ) < 0.692e5 / (125 * 9.8) ∧ (0.692e5 : ℝ) / (125 * 9.8) < 56.5 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Landau velocity Δ/p₀. -/
theorem landau_velocity : (58.7 : ℝ) < 8.62 * kB / (1.92e10 * 1.054571817e-34) ∧
    8.62 * kB / (1.92e10 * 1.054571817e-34) < (58.8 : ℝ) := by
  unfold kB; constructor <;> norm_num

/-- Second sound at T → 0: (c/√3)² = c²/3 with c = 238.3: 137.5² < 238.3²/3 < 137.6². -/
theorem second_sound_low_T : (137.5 : ℝ) ^ 2 < 238.3 ^ 2 / 3 ∧ (238.3 : ℝ) ^ 2 / 3 < 137.6 ^ 2 := by
  constructor <;> norm_num

end WikiPhysics.SuperfluidHelium4
