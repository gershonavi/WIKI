import WikiPhysics.Basic

/-!
# Quantum size effect (אפקט הגודל הקוונטי)

No new experimental axiom; the electron mass `m_e` (CODATA bar, `WikiPhysics.Basic`) is used.
Effective masses (GaAs 0.067; CdSe 0.13 and 0.45), the CdSe gap 1.74 eV and its dielectric
constant 10.6 are input numbers.

Exact checks:
* infinite well: `E_n = n² E₁`, so `E₂ = 4E₁`, `E₃ = 9E₁` and the spacing `E₂ − E₁ = 3E₁`;
* ground level of a 10 nm GaAs well, `E₁ = π²ħ²/(2 m* L²)` in eV, is between 0.0560 and 0.0562;
* the 2D density of states per unit area with spin, `g = m*/(π ħ²)`, is the derivative of
  `n(E) = m* E/(π ħ²)`; and one subband contributes `g ΔE` electrons;
* level spacing scales as `1/L²`: halving L multiplies E₁ by 4.
-/

namespace WikiPhysics.QuantumSizeEffect

open WikiPhysics Real

def hbar : ℝ := 1.054571817e-34

theorem level_ratios (E1 : ℝ) : (2 : ℝ) ^ 2 * E1 = 4 * E1 ∧ (3 : ℝ) ^ 2 * E1 = 9 * E1 ∧
    (2 : ℝ) ^ 2 * E1 - 1 ^ 2 * E1 = 3 * E1 := by
  refine ⟨by ring, by ring, by ring⟩

/-- Ground level of a 10 nm GaAs well, in eV. -/
noncomputable def E1_GaAs : ℝ := π ^ 2 * hbar ^ 2 / (2 * (0.067 * m_e) * (10e-9) ^ 2) / e

theorem gaas_well : 0.0560 < E1_GaAs ∧ E1_GaAs < 0.0562 := by
  obtain ⟨m1, m2⟩ := m_e_bar
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have hm := m_e_pos
  have hpi2a : (3.1415 : ℝ) ^ 2 < π ^ 2 := by nlinarith
  have hpi2b : π ^ 2 < (3.1416 : ℝ) ^ 2 := by nlinarith
  unfold E1_GaAs hbar e
  rw [div_div]
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

theorem dos_2d (m hb E : ℝ) (hb0 : hb ≠ 0) :
    HasDerivAt (fun x => m * x / (π * hb ^ 2)) (m / (π * hb ^ 2)) E := by
  have h := (hasDerivAt_id E).const_mul m
  have h2 := h.div_const (π * hb ^ 2)
  simpa using h2

theorem halving_width (C L : ℝ) (hL : L ≠ 0) : C / (L / 2) ^ 2 = 4 * (C / L ^ 2) := by
  field_simp <;> ring

end WikiPhysics.QuantumSizeEffect
