import WikiPhysics.Basic

/-!
# Canonical quantum gravity (כבידה קוונטית קנונית)

There is no experimental test of canonical quantum gravity. The only experimental axiom is
the Newtonian constant `G` (CODATA 2018/2022: `6.67430(15) × 10⁻¹¹ m³ kg⁻¹ s⁻²`), used to
evaluate the Planck length; that check is **propagation only** (a definition evaluated
inside the bar of its input), not a prediction. The file also checks:
* counting of degrees of freedom: ADM variables `h_ij, π^ij` (12 per point) minus twice the
  4 first-class constraints leave 4, i.e. 2 configuration degrees of freedom (the two
  graviton polarizations); Ashtekar variables (`A, E`: 18) minus twice 7 constraints
  (3 Gauss + 3 diffeomorphism + 1 Hamiltonian) give the same 2;
* the DeWitt supermetric `G^{ijkl} = h^{ik}h^{jl} + h^{il}h^{jk} − 2h^{ij}h^{kl}` (flat `h = δ`)
  is negative on the conformal mode `δh = εδ` (value `−12ε²`) and positive on the traceless
  `δh = diag(1, −1, 0)` (value 4);
* the parametrized particle: on plane waves the constraint `p_t + p²/2m` vanishes iff
  `ω = ħk²/2m`, i.e. the Schrödinger equation emerges from a vanishing Hamiltonian;
* the loop-quantum-gravity area gap `4√3 π γ` (in units of `l_P²`) for `γ = 0.2375`
  (used as an input): between 5.16 and 5.18;
* the lapse of the Schwarzschild metric at the Earth's surface: `GM/(r c²) ≈ 6.96 × 10⁻¹⁰`
  with `GM⊕ = 3.986004418 × 10¹⁴ m³/s²`, `r = 6.371 × 10⁶ m` (inputs).
-/

namespace WikiPhysics.CanonicalQuantumGravity

open WikiPhysics Real

/-! ## Degrees of freedom -/

theorem adm_dof : ((12:ℤ) - 2 * 4) / 2 = 2 := by norm_num
theorem ashtekar_dof : ((18:ℤ) - 2 * (3 + 3 + 1)) / 2 = 2 := by norm_num

/-! ## DeWitt supermetric on flat `h_ij = δ_ij` -/

/-- `G(δh, δh) = 2 Σ δh_ij² − 2 (tr δh)²` for symmetric `δh`. -/
def dewitt (sumsq tr : ℝ) : ℝ := sumsq + sumsq - 2 * tr ^ 2

/-- Conformal mode `δh = ε δ`: `Σ δh_ij² = 3ε²`, `tr = 3ε`. -/
theorem conformal_negative (ε : ℝ) (hε : ε ≠ 0) : dewitt (3 * ε ^ 2) (3 * ε) = -12 * ε ^ 2 ∧
    dewitt (3 * ε ^ 2) (3 * ε) < 0 := by
  unfold dewitt
  constructor
  · ring
  · have : 0 < ε ^ 2 := by positivity
    nlinarith

/-- Traceless `δh = diag(1, −1, 0)`: `Σ δh_ij² = 2`, `tr = 0`. -/
theorem traceless_positive : dewitt 2 0 = 4 := by unfold dewitt; norm_num

/-! ## Parametrized particle -/

theorem parametrized_particle (ħ m k ω : ℝ) (hħ : ħ ≠ 0) (hm : m ≠ 0) :
    (-(ħ * ω) + (ħ * k) ^ 2 / (2 * m) = 0) ↔ ω = ħ * k ^ 2 / (2 * m) := by
  constructor
  · intro h
    have h2 : ħ * ω = ħ * (ħ * k ^ 2 / (2 * m)) := by
      have : (ħ * k) ^ 2 / (2 * m) = ħ * (ħ * k ^ 2 / (2 * m)) := by ring
      linarith
    exact mul_left_cancel₀ hħ h2
  · intro h
    rw [h]; ring

/-! ## Planck length (propagation only) -/

axiom G : ℝ
axiom G_bar : (6.67430e-11 - 0.00015e-11:ℝ) ≤ G ∧ G ≤ 6.67430e-11 + 0.00015e-11

/-- `l_P² = ħ G / c³ = h G / (2π c³)`. -/
noncomputable def lP2 : ℝ := h * G / (2 * π * c ^ 3)

theorem lP2_bounds : (2.611e-70:ℝ) < lP2 ∧ lP2 < 2.614e-70 := by
  unfold lP2 h c
  have hG := G_bar
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hpos : (0:ℝ) < 2 * π * 299792458 ^ 3 := by positivity
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith [hG.1]
  · rw [div_lt_iff₀ hpos]; nlinarith [hG.2]

/-! ## Area gap of loop quantum gravity -/

theorem area_gap : (5.16:ℝ) < 4 * Real.sqrt 3 * π * 0.2375 ∧ 4 * Real.sqrt 3 * π * 0.2375 < 5.18 := by
  have s1 : (1.732:ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have s2 : Real.sqrt 3 < (1.7321:ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have lo : (1.732:ℝ) * 3.1415 < Real.sqrt 3 * π := mul_lt_mul'' s1 p1 (by norm_num) (by norm_num)
  have hi : Real.sqrt 3 * π < (1.7321:ℝ) * 3.1416 :=
    mul_lt_mul'' s2 p2 (Real.sqrt_nonneg 3) (le_of_lt Real.pi_pos)
  constructor <;> nlinarith

/-! ## Lapse at the Earth's surface -/

theorem earth_lapse : (6.96e-10:ℝ) < 3.986004418e14 / (6.371e6 * c ^ 2) ∧
    3.986004418e14 / (6.371e6 * c ^ 2) < (6.97e-10:ℝ) := by
  unfold c; constructor <;> norm_num

end WikiPhysics.CanonicalQuantumGravity
