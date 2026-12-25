import WikiPhysics.Basic

/-!
# Absolute negative conductivity (מוליכות שלילית מוחלטת)

No new experimental axiom; the electron mass `m_e` (CODATA bar, `WikiPhysics.Basic`) is the only
measured input. The GaAs effective mass `0.067 m_e` and the 100 GHz frequency are input numbers.

Exact checks:
* monoenergetic electrons in 3D with `τ ∝ ε^r`: the Boltzmann-equation conductivity is
  `σ = (2/3)(3/2 + r) n e² τ/m = (1 + 2r/3) n e² τ/m`, negative exactly when `r < −3/2`;
* dielectric relaxation with `σ < 0`: a charge fluctuation `ρ₀ exp(−σ t/ε)` grows (`> ρ₀` for t > 0);
* the cubic current–field law `j = σ_d E + γ E³` with `σ_d < 0 < γ` vanishes at
  `E* = √(−σ_d/γ)`, where its slope `σ_d + 3γE*² = −2σ_d` is positive (stable domains);
* microwave-induced resistance oscillations in GaAs: the cyclotron-resonance field for 100 GHz,
  `B = 2π f m*/e`, is between 0.2392 and 0.2395 T; the zero-resistance minima at
  `ω/ω_c = j + 1/4` lie at `B_c/(j + 1/4)`, i.e. `0.8 B_c` and `B_c/2.25` for j = 1, 2.
-/

namespace WikiPhysics.AbsoluteNegativeConductivity

open WikiPhysics Real

theorem monoenergetic_factor (r : ℝ) : 2 / 3 * (3 / 2 + r) = 1 + 2 * r / 3 := by ring

theorem negative_iff (r : ℝ) : 1 + 2 * r / 3 < 0 ↔ r < -3 / 2 := by
  constructor <;> intro h <;> linarith

theorem fluctuation_grows (ρ₀ σ ε t : ℝ) (hρ : 0 < ρ₀) (hσ : σ < 0) (hε : 0 < ε) (ht : 0 < t) :
    ρ₀ < ρ₀ * Real.exp (-σ * t / ε) := by
  have hx : 0 < -σ * t / ε := by
    apply div_pos _ hε
    nlinarith
  have h1 := Real.add_one_lt_exp hx.ne'
  have h2 : 1 < Real.exp (-σ * t / ε) := by linarith
  nlinarith

theorem domain_field (σd γ : ℝ) (hσ : σd < 0) (hγ : 0 < γ) :
    σd * Real.sqrt (-σd / γ) + γ * Real.sqrt (-σd / γ) ^ 3 = 0 ∧
      0 < σd + 3 * γ * Real.sqrt (-σd / γ) ^ 2 := by
  have hpos : 0 ≤ -σd / γ := div_nonneg (by linarith) hγ.le
  have hsq : Real.sqrt (-σd / γ) ^ 2 = -σd / γ := Real.sq_sqrt hpos
  have hγ' : γ ≠ 0 := hγ.ne'
  have key : γ * Real.sqrt (-σd / γ) ^ 2 = -σd := by rw [hsq]; field_simp
  constructor
  · have : Real.sqrt (-σd / γ) ^ 3 = Real.sqrt (-σd / γ) ^ 2 * Real.sqrt (-σd / γ) := by ring
    rw [this]
    linear_combination Real.sqrt (-σd / γ) * key
  · have h3 : σd + 3 * γ * Real.sqrt (-σd / γ) ^ 2 = -2 * σd := by linear_combination 3 * key
    rw [h3]; linarith

/-- Cyclotron-resonance field (T) for 100 GHz in GaAs, `m* = 0.067 m_e`. -/
noncomputable def Bc : ℝ := 2 * π * 1e11 * (0.067 * m_e) / e

theorem gaas_resonance_field : 0.2392 < Bc ∧ Bc < 0.2395 := by
  obtain ⟨m1, m2⟩ := m_e_bar
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have hm := m_e_pos
  unfold Bc e
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith

theorem zero_resistance_minima (B : ℝ) : B / (1 + 1 / 4) = 0.8 * B ∧ B / (2 + 1 / 4) = B / 2.25 := by
  constructor <;> ring

end WikiPhysics.AbsoluteNegativeConductivity
