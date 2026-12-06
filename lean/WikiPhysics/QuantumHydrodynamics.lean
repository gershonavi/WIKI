import WikiPhysics.Basic

/-!
# Quantum hydrodynamics (הידרודינמיקה קוונטית)

* **Quantum potential of the oscillator ground state.** With σ² = ħ/(2mω), the Bohm potential of the Gaussian,
  Q = −(ħ²/2m)(x²/(4σ⁴) − 1/(2σ²)), satisfies Q + mω²x²/2 = ħω/2 for every x: a static quantum fluid.
* **Experimental axiom.** Circulation of vortex rings in He II (Rayfield & Reif 1964):
  κ = (1.00 ± 0.03)·10⁻⁷ m²/s. The Onsager–Feynman quantum h/m₄ lies inside the bar;
  h/(2m₄) and 2h/m₄ are excluded.
* **Numbers.** Electron wave packet of 1 Å doubles its width in 2√3 mσ₀²/ħ, between 2.99 and 3.00·10⁻¹⁶ s;
  Feynman vortex density 2Ω/κ at Ω = 1 rad/s: between 2.00·10⁷ and 2.01·10⁷ m⁻²;
  Landau roton velocity Δ/p₀: between 58.7 and 58.9 m/s.
-/

namespace WikiPhysics.QuantumHydrodynamics

theorem oscillator_quantum_potential (m ω ħ x : ℝ) (hm : 0 < m) (hω : 0 < ω) (hħ : 0 < ħ) :
    -(ħ ^ 2 / (2 * m)) * (x ^ 2 / (4 * (ħ / (2 * m * ω)) ^ 2) - 1 / (2 * (ħ / (2 * m * ω)))) +
      m * ω ^ 2 * x ^ 2 / 2 = ħ * ω / 2 := by
  field_simp
  ring

/-- Rayfield & Reif (1964), in units of 10⁻⁷ m²/s. -/
axiom kappa : ℝ
axiom kappa_measured : (pm 1.00 0.03).mem kappa

/-- ⁴He atomic mass, kg. -/
def m4 : ℝ := 4.00260325413 * 1.66053906660e-27

theorem h_over_m4 : (0.9969 : ℝ) < h / m4 * 1e7 ∧ h / m4 * 1e7 < 0.9970 := by
  unfold h m4; constructor <;> norm_num

theorem onsager_feynman_within_error_bar : (pm 1.00 0.03).mem (h / m4 * 1e7) := by
  obtain ⟨a, b⟩ := h_over_m4
  constructor
  · show (1.00 : ℝ) - 0.03 ≤ h / m4 * 1e7; linarith
  · show h / m4 * 1e7 ≤ (1.00 : ℝ) + 0.03; linarith

theorem half_quantum_excluded : ¬ (pm 1.00 0.03).mem (h / (2 * m4) * 1e7) := by
  unfold h m4
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem double_quantum_excluded : ¬ (pm 1.00 0.03).mem (2 * h / m4 * 1e7) := by
  unfold h m4
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem electron_spreading :
    (2.99e-16 : ℝ) < 3.4641 * 9.1093837e-31 * (1e-10) ^ 2 / 1.0545718e-34 ∧
    (3.4642 : ℝ) * 9.1093837e-31 * (1e-10) ^ 2 / 1.0545718e-34 < 3.00e-16 := by
  constructor <;> norm_num

theorem two_sqrt3 : (3.4641 : ℝ) < 2 * Real.sqrt 3 ∧ 2 * Real.sqrt 3 < 3.4642 := by
  have h1 : (1.73205 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : Real.sqrt 3 < 1.73210 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> linarith

theorem vortex_density : (2.00e7 : ℝ) < 2 * 1 / (h / m4) ∧ 2 * 1 / (h / m4) < 2.01e7 := by
  unfold h m4; constructor <;> norm_num

theorem landau_roton : (58.7 : ℝ) < 8.62 * kB / (1.92e10 * 1.0545718e-34) ∧
    8.62 * kB / (1.92e10 * 1.0545718e-34) < 58.9 := by
  unfold kB; constructor <;> norm_num

end WikiPhysics.QuantumHydrodynamics
