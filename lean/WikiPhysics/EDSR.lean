import WikiPhysics.Basic

/-!
# Electric dipole spin resonance

Checks for the Hebrew article "תהודת ספין דיפולית חשמלית":

* the ESR frequency of a free electron, `f = g μ_B B / h`, is 28.0 GHz at 1 T
  (with `g` and `μ_B` as measured axioms, `h` exact);
* in the Kane model the ratio of the spin–orbit coupling to the vacuum (Lorentz) coupling is
  `U/U_v = (m₀/m*)(m₀c²/E_G)`, about `1.5·10⁸` in InSb;
* the combined-resonance ratio `ω_S/ω_C = |g| m*/(2 m₀)` in InSb;
* for a quantum dot with Rashba coupling, the spin-flip (Rabi) energy is the Zeeman energy
  times `x₀/l_so`;
* the Van Vleck suppression factor between Kramers partners enters the rate squared.
-/

namespace WikiPhysics.EDSR

open WikiPhysics

/-- Bohr magneton (J/T), CODATA 2018. -/
axiom μB : ℝ
axiom μB_bar : (pm 9.2740100783e-24 2.8e-33).mem μB

/-- Free-electron g-factor (magnitude), CODATA 2018. -/
axiom ge : ℝ
axiom ge_bar : (pm 2.00231930436 1e-12).mem ge

/-- ESR frequency at 1 T: `28.0 GHz < g μ_B · 1 T / h < 28.05 GHz`. -/
theorem esr_frequency : (28.0e9 : ℝ) < ge * μB / h ∧ ge * μB / h < (28.05e9 : ℝ) := by
  obtain ⟨g1, g2⟩ := ge_bar
  obtain ⟨m1, m2⟩ := μB_bar
  simp only [pm] at g1 g2 m1 m2
  have hh : (0 : ℝ) < h := by unfold h; norm_num
  have hg : (0 : ℝ) < ge := by linarith
  have lo : (2.00231930436 - 1e-12 : ℝ) * (9.2740100783e-24 - 2.8e-33) ≤ ge * μB :=
    mul_le_mul g1 m1 (by norm_num) hg.le
  have hi : ge * μB ≤ (2.00231930436 + 1e-12 : ℝ) * (9.2740100783e-24 + 2.8e-33) :=
    mul_le_mul g2 m2 (by linarith) (by norm_num)
  unfold h at hh ⊢
  constructor
  · rw [lt_div_iff₀ hh]
    have : (28.0e9 : ℝ) * 6.62607015e-34 <
        (2.00231930436 - 1e-12) * (9.2740100783e-24 - 2.8e-33) := by norm_num
    linarith
  · rw [div_lt_iff₀ hh]
    have : (2.00231930436 + 1e-12 : ℝ) * (9.2740100783e-24 + 2.8e-33) <
        28.05e9 * 6.62607015e-34 := by norm_num
    linarith

/-- Kane model: `U = eẼ ħ²k/(m* E_G)` against `U_v = eẼ ħ²k/(m₀² c²)`. -/
theorem kane_ratio (eE ħ k ms m0 EG c0 : ℝ) (hE : eE ≠ 0) (hħ : ħ ≠ 0) (hk : k ≠ 0)
    (hms : ms ≠ 0) (hm0 : m0 ≠ 0) (hG : EG ≠ 0) (hc : c0 ≠ 0) :
    (eE * ħ ^ 2 * k / (ms * EG)) / (eE * ħ ^ 2 * k / (m0 ^ 2 * c0 ^ 2))
      = (m0 / ms) * (m0 * c0 ^ 2 / EG) := by
  field_simp <;> ring

/-- InSb: `m*/m₀ = 0.014`, `E_G = 0.235` eV, `m₀c² = 0.511·10⁶` eV: the ratio exceeds `10⁸`. -/
theorem insb_ratio : (1.5e8 : ℝ) < (1 / 0.014) * (0.511e6 / 0.235) ∧
    (1 / 0.014 : ℝ) * (0.511e6 / 0.235) < 1.6e8 := by
  constructor <;> norm_num

/-- Combined resonance: `ω_S/ω_C = (|g| μ_B B/ħ)/(eB/m*) = |g| m*/(2m₀)` since `μ_B = eħ/2m₀`. -/
theorem spin_cyclotron (g e ħ m0 ms B : ℝ) (he : e ≠ 0) (hħ : ħ ≠ 0) (hm0 : m0 ≠ 0)
    (hms : ms ≠ 0) (hB : B ≠ 0) :
    (g * (e * ħ / (2 * m0)) * B / ħ) / (e * B / ms) = g * ms / (2 * m0) := by
  field_simp <;> ring

theorem insb_spin_cyclotron : (0.35 : ℝ) < 51 * 0.014 / 2 ∧ (51 * 0.014 / 2 : ℝ) < 0.36 := by
  constructor <;> norm_num

/-- Quantum dot: displacement `x₀ = eE/(m* ω₀²)` and spin–orbit length `l_so = ħ²/(m* α_R)`;
the effective transverse field is `B·x₀/l_so`, so the Rabi energy is `E_Z x₀/l_so`. -/
theorem dot_rabi (EZ x0 lso : ℝ) (hl : lso ≠ 0) : EZ * (x0 / lso) = EZ * x0 / lso := by
  ring

/-- `x₀/l_so = eE α_R/(ħ² ω₀²)`: the effective mass cancels. -/
theorem dot_ratio (eE ms ω0 ħ αR : ℝ) (hm : ms ≠ 0) (hω : ω0 ≠ 0) (hħ : ħ ≠ 0) (hα : αR ≠ 0) :
    (eE / (ms * ω0 ^ 2)) / (ħ ^ 2 / (ms * αR)) = eE * αR / (ħ ^ 2 * ω0 ^ 2) := by
  field_simp <;> ring

/-- Van Vleck cancellation: if the matrix element is reduced by `r = ħω_S/ΔE`, the
transition rate (∝ |matrix element|²) is reduced by `r²`. -/
theorem kramers_rate (M r : ℝ) : (r * M) ^ 2 = r ^ 2 * M ^ 2 := by ring

end WikiPhysics.EDSR
