import WikiPhysics.Basic

/-!
# Tunable metamaterial — magnetic tuning with YIG, and the LC-tuning numbers

* Experimental axiom: gyromagnetic ratio of monocrystalline YIG spheres (Pacewicz, Krupka, Salski,
  Aleshkevych, Kopyt, Sci. Rep. 9, 9434 (2019)): γ/2π = 2.8 MHz/Oe, given to two significant figures;
  the bar used is the rounding interval [2.75, 2.85] MHz/Oe (no ± is published), i.e. a consistency check.
* Theory: Fe³⁺ is an S-state ion (L = 0), so g = g_e = 2.00232 and γ/2π = g μ_B/h = 2.8025 MHz/Oe — inside.
* Excluded: purely orbital moment (g = 1, 1.40 MHz/Oe) and an L = S Landé value (g = 3/2, 2.10 MHz/Oe).
* Worked numbers: varactor-tuned SRR (1.62 → 3.79 GHz), μ_B/h, high-impedance-surface inductance and
  the halving of f₀ when C is multiplied by 4.
-/

namespace WikiPhysics.TunableMetamaterial

/-- μ_B/h in MHz per gauss: 9.2740100783e-24 / 6.62607015e-34 × 1e-4 / 1e6. -/
noncomputable def muB_over_h : ℝ := 9.2740100783e-24 / h * 1e-4 / 1e6

theorem muB_h_bounds : 1.3996 < muB_over_h ∧ muB_over_h < 1.3997 := by
  unfold muB_over_h h; constructor <;> norm_num

/-- Pacewicz et al. 2019: γ/2π = 2.8 MHz/Oe (rounding interval). -/
axiom gamma_yig : ℝ
axiom gamma_yig_measured : (⟨2.75, 2.85⟩ : Bar).mem gamma_yig

theorem spin_only_within_error_bar : (⟨2.75, 2.85⟩ : Bar).mem (2.00232 * muB_over_h) := by
  obtain ⟨a, b⟩ := muB_h_bounds; constructor <;> norm_num <;> linarith

theorem orbital_excluded : ¬ (⟨2.75, 2.85⟩ : Bar).mem (1 * muB_over_h) := by
  obtain ⟨a, b⟩ := muB_h_bounds
  rintro ⟨h1, _⟩; change (2.75 : ℝ) ≤ 1 * muB_over_h at h1; linarith

theorem lande_L_eq_S_excluded : ¬ (⟨2.75, 2.85⟩ : Bar).mem (3 / 2 * muB_over_h) := by
  obtain ⟨a, b⟩ := muB_h_bounds
  rintro ⟨h1, _⟩; change (2.75 : ℝ) ≤ 3 / 2 * muB_over_h at h1; linarith

/-- Varactor C(V) = C₀/√(1 + V/0.7): at 20 V, C² = 1.44/(1 + 20/0.7). -/
theorem varactor_C : 0.2206 < Real.sqrt (1.2 ^ 2 / (1 + 20 / 0.7)) ∧ Real.sqrt (1.2 ^ 2 / (1 + 20 / 0.7)) < 0.2207 := by
  constructor
  · exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  · exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

/-- f₀ = 1/(2π√(LC)): multiplying C by 4 halves f₀. -/
theorem quarter_C_halves (L C : ℝ) (hL : 0 < L) (hC : 0 < C) :
    Real.sqrt (L * (4 * C)) = 2 * Real.sqrt (L * C) := by
  rw [show L * (4 * C) = 2 ^ 2 * (L * C) by ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

/-- High-impedance surface: L = μ₀ t with t = 1.6 mm. -/
theorem his_inductance : (2.010e-9 : ℝ) < 1.25663706212e-6 * 1.6e-3 ∧ (1.25663706212e-6 : ℝ) * 1.6e-3 < 2.011e-9 := by
  constructor <;> norm_num

theorem yig_shift : (23 : ℝ) / 28 - 18 / 28 = 5 / 28 ∧ (5 : ℝ) / 20 = 0.25 := by
  constructor <;> norm_num

end WikiPhysics.TunableMetamaterial
