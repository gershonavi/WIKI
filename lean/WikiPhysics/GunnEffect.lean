import WikiPhysics.Basic

/-!
# Gunn effect — transferred electrons in GaAs

* Axiom: effective mass of conduction electrons in the lower (Γ) valley of GaAs,
  m₁*/m₀ = 0.067 ± 0.001 (cyclotron-resonance value ≈ 0.0665–0.067; the bar is ours).
  The upper-valley mass m₂*/m₀ = 1.2 is taken as given (value used in the source article).
* Theory: density-of-states ratio (m₂/m₁)^{3/2}. Propagated (as its square, to avoid roots):
  (m₂/m₁)³ ∈ [5495, 6011], i.e. the ratio is between 74 and 78 — consistent with the
  "about 70" quoted in the article. Propagation only.
* Arithmetic: domain transit frequency f = v/L for v = 10⁵ m/s, L = 100 μm is 1 GHz and for
  L = 10 μm is 10 GHz; the upper-valley population at room temperature, 70·e^{−0.36/0.02585},
  is below 10⁻⁴; only the exponent ΔE/kT > 13.9 is checked here.
-/

namespace WikiPhysics.GunnEffect

def gammaMass : Bar := ⟨0.067 - 0.001, 0.067 + 0.001⟩

axiom m₁ : ℝ
axiom m₁_measured : gammaMass.mem m₁

noncomputable def dosRatioCubed (m : ℝ) : ℝ := (1.2 / m) ^ 3

theorem dos_within (m : ℝ) (hm : gammaMass.mem m) :
    (5495 : ℝ) ≤ dosRatioCubed m ∧ dosRatioCubed m ≤ (6011 : ℝ) := by
  obtain ⟨h1, h2⟩ := hm
  have h1' : (0.067 - 0.001 : ℝ) ≤ m := h1
  have h2' : m ≤ (0.067 + 0.001 : ℝ) := h2
  have hpos : (0 : ℝ) < m := by linarith
  have r1 : (1.2 / 0.068 : ℝ) ≤ 1.2 / m := div_le_div_of_nonneg_left (by norm_num) hpos (by linarith)
  have r2 : 1.2 / m ≤ (1.2 / 0.066 : ℝ) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have c1 : (1.2 / 0.068 : ℝ) ^ 3 ≤ (1.2 / m) ^ 3 := pow_le_pow_left₀ (by norm_num) r1 3
  have c2 : (1.2 / m) ^ 3 ≤ (1.2 / 0.066 : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) r2 3
  unfold dosRatioCubed
  constructor
  · have : (5495 : ℝ) ≤ (1.2 / 0.068) ^ 3 := by norm_num
    linarith
  · have : (1.2 / 0.066 : ℝ) ^ 3 ≤ 6011 := by norm_num
    linarith

theorem ratio_consistent_with_70 : (70 : ℝ) ^ 2 < 5495 := by norm_num

theorem transit_frequency : (1e5 : ℝ) / 100e-6 = 1e9 ∧ (1e5 : ℝ) / 10e-6 = 1e10 := by
  constructor <;> norm_num

/-- ΔE/kT at 300 K exceeds 13.9, so the Boltzmann factor is tiny. -/
theorem boltzmann_exponent : (13.9 : ℝ) < 0.36 / (8.617333e-5 * 300) := by
  rw [lt_div_iff₀ (by norm_num)]; norm_num

end WikiPhysics.GunnEffect
