import WikiPhysics.Basic

/-!
# Spin polarization (קיטוב ספין)

**Experimental axioms:** Soulen et al., Science 282, 85 (1998), point-contact Andreev reflection,
published errors: Fe `0.45 ± 0.02`, CrO₂ `0.90 ± 0.036`.
* `moment_estimate_excluded`: the estimate from the magnetic moment, 2.2 Bohr magnetons over 8
  valence electrons `= 0.275`, lies outside the iron bar (the current polarization is not the
  moment polarization);
* `half_metal_outside`: complete polarization `1` lies outside the published CrO₂ bar.

Exact checks:
* `density_matrix`: for `ρ = ½(1 + P·σ)` with `P` along `z`, the weights `(1+P)/2, (1−P)/2` sum to
  1, differ by `P`, and the sum of their squares is `(1+P²)/2`;
* `tilted_axis`: `P = 0.4` measured at 60° gives populations 0.6 and 0.4;
* `proton_argument`: `μ_p B/(k_B T)` at 1 T and 300 K lies between
  3.40e-6 and 3.41e-6; `two_level`: the polarization of two Boltzmann-weighted levels;
* `julliere`: from the tunnelling counts, TMR `= 2P₁P₂/(1 − P₁P₂)`; for 0.45 and 0.42 it is between
  0.466 and 0.467;
* `andreev`: `4 n↓/(n↑+n↓) = 2(1 − P)`;
* `sokolov_ternov`: `8/(5√3)` lies between 0.923 and 0.924;
* `dt_fusion`: the spin-3/2 weights 1, 2/3, 1/3 average to 2/3, and the gain is 3/2;
* `mott_example`, `spin_tune`: the worked numbers.

Not checked: the Clebsch–Gordan coefficients, the derivation of the Sokolov–Ternov effect, and
the figure.
-/

namespace WikiPhysics.SpinPolarization

open WikiPhysics

axiom pFe : ℝ
axiom pFe_measured : (pm 0.45 0.02).mem pFe
axiom pCrO2 : ℝ
axiom pCrO2_measured : (pm 0.90 0.036).mem pCrO2

theorem moment_estimate_excluded : (2.2 / 8 : ℝ) < pFe := by
  obtain ⟨h1, _⟩ := pFe_measured
  have h1' : (0.45 : ℝ) - 0.02 ≤ pFe := h1
  have : (2.2 / 8 : ℝ) < 0.45 - 0.02 := by norm_num
  linarith

theorem half_metal_outside : pCrO2 < 1 := by
  obtain ⟨_, h2⟩ := pCrO2_measured
  have h2' : pCrO2 ≤ (0.90 : ℝ) + 0.036 := h2
  have : (0.90 : ℝ) + 0.036 < 1 := by norm_num
  linarith

theorem density_matrix (P : ℝ) :
    (1 + P) / 2 + (1 - P) / 2 = 1 ∧ (1 + P) / 2 - (1 - P) / 2 = P ∧
    ((1 + P) / 2) ^ 2 + ((1 - P) / 2) ^ 2 = (1 + P ^ 2) / 2 := by
  refine ⟨by ring, by ring, by ring⟩

theorem tilted_axis : (1 + 0.4 * Real.cos (Real.pi / 3)) / 2 = (0.6 : ℝ) ∧
    (1 - 0.4 * Real.cos (Real.pi / 3)) / 2 = (0.4 : ℝ) := by
  rw [Real.cos_pi_div_three]; constructor <;> norm_num

theorem proton_argument : (3.40e-6 : ℝ) < 1.4106068e-26 * 1 / (kB * 300) ∧
    1.4106068e-26 * 1 / (kB * 300) < (3.41e-6 : ℝ) := by
  unfold kB
  constructor <;> norm_num

/-- With populations proportional to `u` and `1/u` the polarization is `(u² − 1)/(u² + 1)`. -/
theorem two_level (u : ℝ) (hu : 0 < u) : (u - 1 / u) / (u + 1 / u) = (u ^ 2 - 1) / (u ^ 2 + 1) := by
  have h1 : u ≠ 0 := hu.ne'
  have h2 : u ^ 2 + 1 ≠ 0 := by positivity
  have h3 : u + 1 / u ≠ 0 := by positivity
  rw [div_eq_div_iff h3 h2]
  field_simp

theorem julliere (P Q : ℝ) (h : 1 - P * Q ≠ 0) :
    let gP := (1 + P) / 2 * ((1 + Q) / 2) + (1 - P) / 2 * ((1 - Q) / 2)
    let gA := (1 + P) / 2 * ((1 - Q) / 2) + (1 - P) / 2 * ((1 + Q) / 2)
    (gP - gA) / gA = 2 * (P * Q) / (1 - P * Q) := by
  intro gP gA
  have e1 : gA = (1 - P * Q) / 2 := by simp only [gA]; ring
  have e2 : gP - gA = P * Q := by simp only [gP, gA]; ring
  rw [e2, e1, div_eq_div_iff (by simpa using h) h]
  ring

theorem julliere_example : (0.466 : ℝ) < 2 * (0.45 * 0.42) / (1 - 0.45 * 0.42) ∧
    2 * (0.45 * 0.42) / (1 - 0.45 * 0.42) < (0.467 : ℝ) := by
  constructor <;> norm_num

theorem andreev (P : ℝ) : 4 * ((1 - P) / 2) = 2 * (1 - P) := by ring

theorem sokolov_ternov : (0.923 : ℝ) < 8 / (5 * Real.sqrt 3) ∧ 8 / (5 * Real.sqrt 3) < (0.924 : ℝ) := by
  have h1 : (1.732 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : Real.sqrt 3 < (1.7321 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hp : (0 : ℝ) < 5 * Real.sqrt 3 := by linarith
  constructor
  · rw [lt_div_iff₀ hp]; linarith
  · rw [div_lt_iff₀ hp]; linarith

theorem dt_fusion : (2 * (1 + 2 / 3 + 1 / 3) / 6 : ℝ) = 2 / 3 ∧ (1 / (2 / 3) : ℝ) = 3 / 2 := by
  constructor <;> norm_num

theorem mott_example : ((1200 - 800) / (1200 + 800) / 0.25 : ℝ) = 0.8 ∧
    (1 / (0.25 ^ 2 * 0.01 ^ 2) : ℝ) = 160000 := by
  constructor <;> norm_num

theorem spin_tune : (103.4 : ℝ) < 45600 * 0.00115965 / 0.510999 ∧
    45600 * 0.00115965 / 0.510999 < (103.5 : ℝ) := by
  constructor <;> norm_num

end WikiPhysics.SpinPolarization
