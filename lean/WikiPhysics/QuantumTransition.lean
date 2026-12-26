import WikiPhysics.Basic

/-!
# Quantum transition (מעבר קוונטי)

What is checked here:
* `amp_sq`: the first-order amplitude of time-dependent perturbation theory contains
  `∫₀ᵗ e^{iΔs} ds = (e^{iΔt} − 1)/(iΔ)`, and `|e^{iΔt} − 1|² = 4 sin²(Δt/2)`; written with
  `Δt = 2y` this is `(cos 2y − 1)² + sin² 2y = 4 sin² y` (exact identity).
* `detailed_balance`: with the Einstein relations `g₁B₁₂ = g₂B₂₁` and the Planck-type energy
  density `ρ = (A/B)/(y − 1)`, `y = e^{hν/kT}`, and Boltzmann populations
  `N₁ = N₂ (g₁/g₂) y`, emission (spontaneous + stimulated) equals absorption (exact algebra).
* `stim_over_spont_microwave`: for 1 GHz at 300 K, `hν/kT ∈ (1.599, 1.600) × 10⁻⁴`, so the
  stimulated rate is about 6250 times the spontaneous one.
* `lyman_alpha_sun`: for 10.204 eV at 5772 K, `hν/kT ∈ (20.51, 20.52)`.
* `matrix_element_sq`: `(128√2/243)² = 32768/59049 ∈ (0.5549, 0.5550)` (units a₀²).
* `dipole_small`: `(k a₀)² < 10⁻⁵` for Lyman-α (λ = 121.567 nm), the size of the corrections
  to the dipole approximation.
* `lifetime_bounds`: `τ(2p) = (3/2)⁸ ħ/(α⁵ mₑc²) ∈ [1.595, 1.596]` ns (infinite nuclear mass),
  with α = 7.2973525693 × 10⁻³ and mₑ = 9.1093837015 × 10⁻³¹ kg taken as given numbers.
* Experimental axiom: the 2p lifetime of hydrogen, 1.60 ± 0.01 ns (beam-foil measurement
  as quoted in the literature; value and bar quoted from memory, treat the bar as ours).
  `lifetime_within_error_bar`: the theory lies inside the bar.

Not checked: the golden-rule limit `sin²(Δt/2)/(Δ/2)² → 2πt δ(Δ)`, the radial integral
`∫ r⁴ e^{−3r/2a} dr`, and the photon density of states; these are derived in the article only.
-/

namespace WikiPhysics.QuantumTransition

open WikiPhysics

theorem amp_sq (y : ℝ) :
    (Real.cos (2 * y) - 1) ^ 2 + Real.sin (2 * y) ^ 2 = 4 * Real.sin y ^ 2 := by
  rw [Real.cos_two_mul, Real.sin_two_mul]
  have hc : Real.cos y ^ 2 = 1 - Real.sin y ^ 2 := by
    have := Real.sin_sq_add_cos_sq y; linarith
  have e1 : (2 * Real.sin y * Real.cos y) ^ 2 = 4 * Real.sin y ^ 2 * Real.cos y ^ 2 := by ring
  rw [e1, hc]; ring

theorem detailed_balance (A B g1 g2 y N2 : ℝ) (hB : B ≠ 0) (hy : 1 < y)
    (hg1 : 0 < g1) (hg2 : 0 < g2) :
    N2 * A + N2 * B * ((A / B) / (y - 1)) =
      (N2 * (g1 / g2) * y) * (B * g2 / g1) * ((A / B) / (y - 1)) := by
  have hy1 : y - 1 ≠ 0 := by linarith
  have h1 : g1 ≠ 0 := ne_of_gt hg1
  have h2 : g2 ≠ 0 := ne_of_gt hg2
  first | (field_simp; ring) | field_simp

theorem stim_over_spont_microwave :
    (1.599e-4 : ℝ) < h * 1e9 / (kB * 300) ∧ h * 1e9 / (kB * 300) < 1.600e-4 := by
  simp only [h, kB]
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

theorem lyman_alpha_sun :
    (20.51 : ℝ) < 10.204 * e / (kB * 5772) ∧ 10.204 * e / (kB * 5772) < 20.52 := by
  simp only [e, kB]
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

theorem matrix_element_sq :
    (128 * Real.sqrt 2 / 243) ^ 2 = 32768 / 59049 ∧
      (0.5549 : ℝ) < 32768 / 59049 ∧ (32768 : ℝ) / 59049 < 0.5550 := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, by norm_num, by norm_num⟩
  rw [div_pow, mul_pow, hs]; norm_num

theorem dipole_small :
    (2 * Real.pi * 5.29177210903e-11 / 121.567e-9) ^ 2 < (1e-5 : ℝ) := by
  have hp1 := Real.pi_gt_d4
  have hp2 := Real.pi_lt_d4
  have h0 : 0 < 2 * Real.pi * 5.29177210903e-11 / 121.567e-9 := by positivity
  have h1 : 2 * Real.pi * 5.29177210903e-11 / 121.567e-9 < (0.0028 : ℝ) := by
    rw [div_lt_iff₀ (by norm_num)]; nlinarith
  nlinarith

def hP : ℝ := 6.62607015e-34
def cL : ℝ := 299792458
def alpha : ℝ := 7.2973525693e-3
def me : ℝ := 9.1093837015e-31

/-- τ = 1/A with A = (2/3)⁸ α⁵ mₑc²/ħ and ħ = h/(2π). -/
noncomputable def tau2p : ℝ := hP / ((2 / 3 : ℝ) ^ 8 * alpha ^ 5 * (2 * Real.pi) * me * cL ^ 2)

theorem lifetime_bounds : (1.595e-9 : ℝ) ≤ tau2p ∧ tau2p ≤ 1.596e-9 := by
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  have hq : 0 < (2 / 3 : ℝ) ^ 8 * alpha ^ 5 * (2 * Real.pi) * me * cL ^ 2 := by
    unfold alpha me cL; have := Real.pi_pos; positivity
  unfold tau2p
  constructor
  · rw [le_div_iff₀ hq]; unfold hP alpha me cL; nlinarith
  · rw [div_le_iff₀ hq]; unfold hP alpha me cL; nlinarith

/-- Measured 2p lifetime of hydrogen (s): 1.60 ± 0.01 ns (bar as quoted; ours). -/
def lifetimeBar : Bar := pm 1.60e-9 0.01e-9
axiom tauMeas : ℝ
axiom tauMeas_bar : lifetimeBar.mem tauMeas

theorem lifetime_within_error_bar : lifetimeBar.mem tau2p := by
  obtain ⟨l, u⟩ := lifetime_bounds
  show (1.60e-9 - 0.01e-9 : ℝ) ≤ tau2p ∧ tau2p ≤ 1.60e-9 + 0.01e-9
  constructor <;> norm_num <;> linarith

end WikiPhysics.QuantumTransition
