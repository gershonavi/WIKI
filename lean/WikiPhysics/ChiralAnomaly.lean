import WikiPhysics.Basic

/-!
# Chiral anomaly (אנומליה כירלית)

Natural units (ħ = c = 1) for the anomaly equations; SI for the Weyl-semimetal rate.
Inputs quoted from memory: `α = 1/137.036`, `m_π⁰ = 134.977 MeV`, `f_π = 92.07 MeV`.

Exact derivations:
* `spectral_flow_1d`: in 1+1 dimensions an electric field E shifts all momenta at rate eE;
  with `L/(2π)` states per unit momentum, right-movers are created at `eEL/(2π)` and left-movers
  removed at the same rate, so `d(N_R − N_L)/dt = eEL/π` (the Schwinger anomaly `∂j₅ = eE/π`);
* `landau_flow_3d`: the lowest Landau level has `eB/(2π)` states per unit area and is a 1-d chiral
  channel, so the chiral density changes at `(eB/2π)·(eE/π) = e²EB/(2π²)`;
* `color_factor`: `N_c (Q_u² − Q_d²) = 3 (4/9 − 1/9) = 1`; with one colour the amplitude would be 1/3;
* `hypercharge_cancellation`: per Standard Model generation (left-handed Weyl fields),
  `∑Y = 0`, `∑Y³ = 0`, `∑_{doublets} Y = 0`, `∑_{triplets} Y = 0`.

Numbers:
* `pion_width_value`: `Γ = α² m³/(64π³ f²)` lies in (7.77, 7.80)×10⁻⁶ MeV;
* `weyl_rate`: `e²EB/(2π²ħ²)` for E = 1 V/m, B = 1 T lies in (1.16, 1.18)×10²⁹ m⁻³ s⁻¹;
* `sphaleron_exponent`: `16π²/g² = 4π/α_W` for `α_W = 1/30` lies in (376.9, 377.0).

Experiment (one axiom):
* `Gamma_exp`: the measured width Γ(π⁰→γγ), `7.80 ± 0.12 eV` (PrimEx-II/PDG, published bar,
  quoted from memory). `pion_width_within_error_bar`; `one_colour_excluded`: with N_c = 1 the
  width would be 9 times smaller and lies far outside the bar.
-/

namespace WikiPhysics.ChiralAnomaly

noncomputable section

theorem spectral_flow_1d (e E L : ℝ) :
    e * E * (L / (2 * Real.pi)) - (-(e * E * (L / (2 * Real.pi)))) = e * E * L / Real.pi := by
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  first | (field_simp; ring) | field_simp

theorem landau_flow_3d (e E B : ℝ) :
    e * B / (2 * Real.pi) * (e * E / Real.pi) = e ^ 2 * E * B / (2 * Real.pi ^ 2) := by
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  first | (field_simp; ring) | field_simp

theorem color_factor : (3 : ℚ) * ((2 / 3) ^ 2 - (1 / 3) ^ 2) = 1 ∧
    (1 : ℚ) * ((2 / 3) ^ 2 - (1 / 3) ^ 2) = 1 / 3 := by norm_num

/-- Hypercharges (Q = T₃ + Y) of one generation of left-handed Weyl fields with multiplicities:
Q_L (6), u^c (3), d^c (3), L (2), e^c (1). -/
theorem hypercharge_cancellation :
    (6 : ℚ) * (1 / 6) + 3 * (-2 / 3) + 3 * (1 / 3) + 2 * (-1 / 2) + 1 * 1 = 0 ∧
    (6 : ℚ) * (1 / 6) ^ 3 + 3 * (-2 / 3) ^ 3 + 3 * (1 / 3) ^ 3 + 2 * (-1 / 2) ^ 3 + 1 * 1 ^ 3 = 0 ∧
    (3 : ℚ) * (1 / 6) + 1 * (-1 / 2) = 0 ∧
    (2 : ℚ) * (1 / 6) + (-2 / 3) + (1 / 3) = 0 := by norm_num

def alpha : ℝ := 1 / 137.036
def mpi : ℝ := 134.977
def fpi : ℝ := 92.07

/-- Width Γ(π⁰ → γγ) in MeV. -/
def Gamma_th : ℝ := alpha ^ 2 * mpi ^ 3 / (64 * Real.pi ^ 3 * fpi ^ 2)

theorem pi_cube_bounds : (3.1415 : ℝ) ^ 3 < Real.pi ^ 3 ∧ Real.pi ^ 3 < (3.1416 : ℝ) ^ 3 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have p0 := Real.pi_pos
  have s1 : (3.1415 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith
  have s2 : Real.pi ^ 2 < (3.1416 : ℝ) ^ 2 := by nlinarith
  constructor <;> nlinarith

theorem pion_width_value : (7.77e-6 : ℝ) < Gamma_th ∧ Gamma_th < 7.80e-6 := by
  have h := pi_cube_bounds
  have hpos : (0 : ℝ) < 64 * Real.pi ^ 3 * fpi ^ 2 := by unfold fpi; positivity
  unfold Gamma_th
  constructor
  · rw [lt_div_iff₀ hpos]; unfold alpha mpi fpi; nlinarith [h.2]
  · rw [div_lt_iff₀ hpos]; unfold alpha mpi fpi; nlinarith [h.1]

theorem weyl_rate : (1.16e29 : ℝ) < (1.602176634e-19) ^ 2 * 1 * 1 / (2 * Real.pi ^ 2 * (1.054571817e-34) ^ 2) ∧
    (1.602176634e-19 : ℝ) ^ 2 * 1 * 1 / (2 * Real.pi ^ 2 * (1.054571817e-34) ^ 2) < 1.18e29 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have p0 := Real.pi_pos
  have s1 : (3.1415 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith
  have s2 : Real.pi ^ 2 < (3.1416 : ℝ) ^ 2 := by nlinarith
  have hpos : (0 : ℝ) < 2 * Real.pi ^ 2 * (1.054571817e-34) ^ 2 := by positivity
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

theorem sphaleron_exponent : (376.9 : ℝ) < 4 * Real.pi / (1 / 30) ∧ 4 * Real.pi / (1 / 30) < 377.0 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  constructor <;> norm_num <;> linarith

/-- Measured Γ(π⁰ → γγ) in MeV. -/
axiom Gamma_exp : ℝ
axiom Gamma_exp_bar : (7.68e-6 : ℝ) ≤ Gamma_exp ∧ Gamma_exp ≤ 7.92e-6

theorem pion_width_within_error_bar : 7.68e-6 ≤ Gamma_th ∧ Gamma_th ≤ 7.92e-6 := by
  have := pion_width_value
  constructor <;> linarith

theorem one_colour_excluded : Gamma_th / 9 < Gamma_exp := by
  have := pion_width_value; have := Gamma_exp_bar
  linarith

end

end WikiPhysics.ChiralAnomaly
