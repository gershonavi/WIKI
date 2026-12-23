import WikiPhysics.Basic

/-!
# Anderson's rule — band offsets from electron affinities, and how it fails for GaAs/AlAs

* Experimental axiom: valence-band offset of the GaAs/AlAs heterojunction, ΔE_v = 0.53 ± 0.05 eV.
  0.53 eV is the value recommended by Vurgaftman, Meyer and Ram-Mohan (J. Appl. Phys. 89, 5815,
  2001); the ±0.05 eV bar is a representative spread of the experimental values they compile,
  not a single quoted uncertainty.
* Exclusions: Anderson's rule with χ(GaAs) = 4.07, E_g = 1.43, χ(AlAs) = 3.5, E_g = 2.16 eV gives
  0.16 eV, outside the bar; the common-anion rule (0) is outside; the 60:40 rule applied to the
  direct-gap difference (E_g^Γ(AlAs) ≈ 3.0 eV) gives 0.628 eV, outside. The 65:35 rule gives
  0.5495 eV, inside (`within_error_bar`) — this is an empirical rule fitted to such data, so
  agreement is expected, not a test of a theory.
* Theory (algebra): ΔE_c = χ₂ − χ₁ and ΔE_c + ΔE_v = ΔE_g; worked offsets for Si/Ge and the
  broken-gap InAs/GaSb; the depletion-voltage split V₁/V₂ = ε₂N₂/(ε₁N₁).
-/

namespace WikiPhysics.AndersonRule

def vbo : Bar := ⟨0.53 - 0.05, 0.53 + 0.05⟩

axiom dEv : ℝ
axiom dEv_measured : vbo.mem dEv

/-- Anderson: valence band edge at −(χ + E_g); offset = (χ₂ + E_g2) − (χ₁ + E_g1). -/
def andersonVBO (chi1 eg1 chi2 eg2 : ℝ) : ℝ := (chi2 + eg2) - (chi1 + eg1)

theorem anderson_gaas_alas : andersonVBO 4.07 1.43 3.5 2.16 = 0.16 := by
  unfold andersonVBO; norm_num

theorem anderson_excluded : ¬ vbo.mem (andersonVBO 4.07 1.43 3.5 2.16) := by
  rw [anderson_gaas_alas]; rintro ⟨h, _⟩
  have h' : (0.53 - 0.05 : ℝ) ≤ 0.16 := h
  norm_num at h'

theorem common_anion_excluded : ¬ vbo.mem 0 := by
  rintro ⟨h, _⟩
  have h' : (0.53 - 0.05 : ℝ) ≤ 0 := h
  norm_num at h'

theorem rule_60_40_excluded : ¬ vbo.mem (0.40 * (3.0 - 1.43)) := by
  rintro ⟨_, h⟩
  have h' : (0.40 * (3.0 - 1.43) : ℝ) ≤ 0.53 + 0.05 := h
  norm_num at h'

theorem within_error_bar : vbo.mem (0.35 * (3.0 - 1.43)) := by
  constructor <;> norm_num [vbo]

/-- The conduction- and valence-band offsets add up to the gap difference. -/
theorem offsets_sum (chi1 eg1 chi2 eg2 : ℝ) :
    (chi1 - chi2) + andersonVBO chi1 eg1 chi2 eg2 = eg2 - eg1 := by
  unfold andersonVBO; ring

/-- Si/Ge: ΔE_c = 0.05 eV, Ge valence band 0.51 eV above that of Si (staggered by Anderson). -/
theorem si_ge : (4.05 : ℝ) - 4.0 = 0.05 ∧ (4.05 + 1.12 : ℝ) - (4.0 + 0.66) = 0.51 := by norm_num

/-- InAs/GaSb: the InAs conduction band (4.9 eV below vacuum) lies 0.11 eV below the GaSb
valence band (4.06 + 0.73 = 4.79 eV): broken gap. -/
theorem inas_gasb_broken : (4.9 : ℝ) - (4.06 + 0.73) = 0.11 := by norm_num

/-- Depletion: N₁x₁ = N₂x₂ and V_i = q N_i x_i² / (2ε_i) give V₁/V₂ = ε₂N₂/(ε₁N₁). -/
theorem voltage_split (q N1 N2 x1 x2 e1 e2 : ℝ) (hq : q ≠ 0) (hN1 : N1 ≠ 0) (hN2 : N2 ≠ 0)
    (hx2 : x2 ≠ 0) (he1 : e1 ≠ 0) (he2 : e2 ≠ 0) (hneutral : N1 * x1 = N2 * x2) :
    (q * N1 * x1^2 / (2 * e1)) / (q * N2 * x2^2 / (2 * e2)) = e2 * N2 / (e1 * N1) := by
  have hx1 : x1 = N2 * x2 / N1 := by field_simp; linarith
  subst hx1
  field_simp
  ring

end WikiPhysics.AndersonRule
