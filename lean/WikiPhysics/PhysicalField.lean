import WikiPhysics.Basic

/-!
# Field (physics) — שדה (פיזיקה)

* `chain_identity`: the second difference of cos(n x) is −4 sin²(x/2) cos(n x): the dispersion law of a chain of masses.
* `yukawa_ode`: u = exp(−μ r) satisfies u′ = −μ u and (−μ u)′ = μ² u, the radial equation of a massive static field for u = r φ.
* `two_charges_*`: the superposition example; `sunlight`: energy density and rms field of sunlight.
* `two_modes_cross_term`: energies of fields do not simply add: (a + b)² = a² + b² + 2ab.

**Experimental axioms**: the charged pion mass 139.57039 ± 0.00018 MeV (Particle Data Group), and the range of the nuclear force,
1.4 ± 0.2 fm; the second is a conventional round number and its bar is OURS.
`pion_range_within_error_bar`: ħc/m falls in the bar. `electron_mass_excluded`: a carrier with the mass of the electron gives a range over 300 fm.

**Not checked:** quantisation of fields, the field equations of general relativity, retardation.
-/

namespace WikiPhysics.PhysicalField

noncomputable section

theorem chain_identity (n x : ℝ) :
    Real.cos (n * x + x) + Real.cos (n * x - x) - 2 * Real.cos (n * x) = -(4 * Real.sin (x / 2) ^ 2 * Real.cos (n * x)) := by
  have h1 : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
    have h := Real.cos_two_mul (x / 2)
    have h2 := Real.sin_sq_add_cos_sq (x / 2)
    rw [show 2 * (x / 2) = x by ring] at h
    linarith
  rw [Real.cos_add, Real.cos_sub, h1]; ring

theorem yukawa_ode (μ r : ℝ) : HasDerivAt (fun s => Real.exp (-(μ * s))) (-μ * Real.exp (-(μ * r))) r ∧
    HasDerivAt (fun s => -μ * Real.exp (-(μ * s))) (μ ^ 2 * Real.exp (-(μ * r))) r := by
  have h1 : HasDerivAt (fun s : ℝ => -(μ * s)) (-μ) r := by
    simpa using ((hasDerivAt_id r).const_mul μ).neg
  have h2 : HasDerivAt (fun s => Real.exp (-(μ * s))) (-μ * Real.exp (-(μ * r))) r := by
    convert h1.exp using 1
    ring
  refine ⟨h2, ?_⟩
  convert h2.const_mul (-μ) using 1
  ring

theorem two_charges_x : |8.98755 / 0.1 ^ 2 * 0.6 - (539.3 : ℝ)| < 0.1 := by rw [abs_lt]; constructor <;> norm_num
theorem two_charges_y : |8.98755 / 0.08 ^ 2 - 8.98755 / 0.1 ^ 2 * 0.8 - (685.3 : ℝ)| < 0.1 := by rw [abs_lt]; constructor <;> norm_num

theorem two_modes_cross_term (a b : ℝ) : (a + b) ^ 2 = a ^ 2 + b ^ 2 + 2 * a * b := by ring

/-- energy density 1361 W/m² / c, and E_rms = 716 V/m reproduces it as ε₀ E² -/
theorem sunlight : |1361 / c - (4.54e-6 : ℝ)| < 1e-8 ∧ |8.8541878e-12 * 716 ^ 2 - (4.54e-6 : ℝ)| < 1e-8 := by
  unfold c; constructor <;> rw [abs_lt] <;> constructor <;> norm_num

axiom m_pion : ℝ
/-- MeV, Particle Data Group -/
axiom m_pion_bar : (pm 139.57039 0.00018).mem m_pion

/-- ħc in MeV·fm from the exact SI constants -/
def hbarc : ℝ := h * c / (2 * Real.pi) / e * 1e9

theorem hbarc_value : (197.32 : ℝ) < hbarc ∧ hbarc < (197.34 : ℝ) := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have hp := Real.pi_pos
  have k1 : (619.92 : ℝ) < h * c / 2 / e * 1e9 := by unfold h c e; norm_num
  have k2 : h * c / 2 / e * 1e9 < (619.922 : ℝ) := by unfold h c e; norm_num
  have e1 : hbarc = (h * c / 2 / e * 1e9) / Real.pi := by unfold hbarc; ring
  rw [e1]
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

theorem pion_range_within_error_bar : (pm 1.4 0.2).mem (hbarc / m_pion) := by
  obtain ⟨a, b⟩ := m_pion_bar
  obtain ⟨p, q⟩ := hbarc_value
  have a' : (139 : ℝ) < m_pion := lt_of_lt_of_le (by norm_num) a
  have b' : m_pion < (140 : ℝ) := lt_of_le_of_lt b (by norm_num)
  have hm : 0 < m_pion := by linarith
  constructor
  · show (1.4 - 0.2 : ℝ) ≤ hbarc / m_pion
    rw [le_div_iff₀ hm]; nlinarith
  · show hbarc / m_pion ≤ (1.4 + 0.2 : ℝ)
    rw [div_le_iff₀ hm]; nlinarith

theorem electron_mass_excluded : (300 : ℝ) < hbarc / 0.511 := by
  obtain ⟨p, _⟩ := hbarc_value
  rw [lt_div_iff₀ (by norm_num)]; linarith

end

end WikiPhysics.PhysicalField
