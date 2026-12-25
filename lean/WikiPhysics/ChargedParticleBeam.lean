import WikiPhysics.Basic

/-!
# Charged particle beam (קרן חלקיקים טעונים)

No experimental axiom: the LHC numbers below are the published **design** parameters
(2808 bunches, 1.15 × 10¹¹ protons per bunch, revolution frequency 11 245 Hz, 7 TeV,
normalised emittance 3.75 µm, β* = 0.55 m, σ* = 16.7 µm), used as input numbers.

Exact checks:
* space charge of a uniform round beam: with `E = λr/(2π ε₀ a²)`, `B = μ₀ λ v r/(2π a²)` and
  `c² = 1/(μ₀ ε₀)`, the net radial force is `q(E − vB) = qE(1 − v²/c²)`;
* Child–Langmuir: the last step of the derivation, `(16/9) V^{3/2} ε₀ = 4 J √(m/2e) d²`
  gives `J = (4ε₀/9) √(2e/m) V^{3/2}/d²`;
* Twiss parameters: with `γ_T = (1 + α²)/β`, `β γ_T − α² = 1`; in a drift from a waist,
  `β(s) = β* + s²/β*`;
* LHC design: beam current between 0.581 and 0.582 A; stored energy between 362 and 363 MJ;
  head-on luminosity `f n_b N²/(4π σ²)` between 1.19 × 10³⁴ and 1.20 × 10³⁴ cm⁻² s⁻¹;
  beam size `σ* = √(β* ε_n/γ)` between 16.6 and 16.7 µm (with γ = 7461.5).
-/

namespace WikiPhysics.ChargedParticleBeam

open WikiPhysics Real

/-- The magnetic pinch cancels the electric repulsion up to `1 − v²/c²` (with `μ₀ = 1/(ε₀ c²)`). -/
theorem space_charge_net_force (q lam r a v ε₀ μ₀ c' : ℝ) (ha : a ≠ 0) (hε : ε₀ ≠ 0)
    (hc0 : c' ≠ 0) (hμ : μ₀ = 1 / (ε₀ * c' ^ 2)) :
    q * (lam * r / (2 * π * ε₀ * a ^ 2) - v * (μ₀ * lam * v * r / (2 * π * a ^ 2))) =
      q * (lam * r / (2 * π * ε₀ * a ^ 2)) * (1 - v ^ 2 / c' ^ 2) := by
  have hpi : π ≠ 0 := Real.pi_pos.ne'
  rw [hμ]
  field_simp <;> ring

/-- Child–Langmuir law, last algebraic step, with `ε₀` cleared:
`(16/9) V^{3/2} ε₀ = 4 J √(m/2e) d²`. Here `V32 = V^{3/2}`, `s = √(m/2e)`, `t = √(2e/m)`. -/
theorem child_langmuir (J V32 ε₀ s t d : ℝ) (hd : d ≠ 0)
    (hst : s * t = 1) (h : 16 / 9 * V32 * ε₀ = 4 * J * s * d ^ 2) :
    J = 4 * ε₀ / 9 * t * V32 / d ^ 2 := by
  rw [eq_div_iff (pow_ne_zero 2 hd)]
  linear_combination (-(t / 4)) * h - J * d ^ 2 * hst

/-- Twiss invariant. -/
theorem twiss_invariant (α β : ℝ) (hβ : β ≠ 0) : β * ((1 + α ^ 2) / β) - α ^ 2 = 1 := by
  field_simp <;> ring

/-- Drift from a waist: `β(s) = β₀ − 2α₀ s + γ₀ s²` with `α₀ = 0`, `γ₀ = 1/β*`. -/
theorem beta_drift_from_waist (βs s : ℝ) (hβ : βs ≠ 0) :
    βs - 2 * 0 * s + ((1 + 0 ^ 2) / βs) * s ^ 2 = βs + s ^ 2 / βs := by
  field_simp <;> ring

def nb : ℝ := 2808
def Nb : ℝ := 1.15e11
def frev : ℝ := 11245

/-- Beam current `I = n_b N e f`. -/
theorem lhc_current : 0.581 < nb * Nb * e * frev ∧ nb * Nb * e * frev < 0.582 := by
  unfold nb Nb e frev; constructor <;> norm_num

/-- Stored energy at 7 TeV, in joules: `n_b N × 7 × 10¹² eV`. -/
theorem lhc_stored_energy :
    362e6 < nb * Nb * (7e12 * e) ∧ nb * Nb * (7e12 * e) < 363e6 := by
  unfold nb Nb e; constructor <;> norm_num

/-- Head-on luminosity in cm⁻² s⁻¹ (σ = 16.7 µm; the factor 10⁻⁴ converts m⁻² to cm⁻²). -/
noncomputable def lumi : ℝ := frev * nb * Nb ^ 2 / (4 * π * (16.7e-6) ^ 2) * 1e-4

theorem lhc_luminosity : 1.19e34 < lumi ∧ lumi < 1.20e34 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have hK : lumi = (frev * nb * Nb ^ 2 / (4 * (16.7e-6) ^ 2) * 1e-4) / π := by
    have hpi : π ≠ 0 := Real.pi_pos.ne'
    unfold lumi; field_simp <;> ring
  rw [hK]
  unfold frev nb Nb
  constructor
  · rw [lt_div_iff₀ Real.pi_pos]; norm_num; linarith
  · rw [div_lt_iff₀ Real.pi_pos]; norm_num; linarith

/-- rms beam size at the collision point, `σ* = √(β* ε_n / γ)`, in metres. -/
noncomputable def sigma_star : ℝ := Real.sqrt (0.55 * 3.75e-6 / 7461.5)

theorem lhc_beam_size : 16.6e-6 < sigma_star ∧ sigma_star < 16.7e-6 := by
  unfold sigma_star
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

end WikiPhysics.ChargedParticleBeam
