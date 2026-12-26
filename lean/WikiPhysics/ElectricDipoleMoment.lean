import WikiPhysics.Basic

/-!
# Electric dipole moment — מומנט דיפול חשמלי

Exact checks of the derivations in the article:
* `origin_shift`: for charges `q₁, q₂` at `r₁, r₂` (one axis), moving the origin by `a` changes the
  dipole moment by `−(q₁ + q₂) a`; for a neutral pair (`q₂ = −q₁`) it does not change;
* `axis_potential`: on the axis of charges `±q` at `±d/2`, `1/(r − d/2) − 1/(r + d/2) = d/(r² − d²/4)`,
  and `axis_potential_remainder`: this exceeds the dipole term `d/r²` by `d³/(4 r² (r² − d²/4))`;
* `energy_extremes`: `U = −pE cos θ` equals `−pE`, `0`, `+pE` at θ = 0, π/2, π;
* numbers: `debye_SI` (1 D = 10⁻²¹/c C·m ∈ (3.33564, 3.33565)·10⁻³⁰), `water_separation`
  (1.85 D / e ∈ (0.0385, 0.0386) nm), `alignment_ratio` (pE/kT for 1.85 D, 1 MV/m, 300 K
  ∈ (0.00148, 0.00150)); `k_e = 1/(4πε₀)` is taken as 8.9875517862·10⁹ (an input).

**Experimental axiom (our bar).** The dipole moment of a water molecule in the gas phase,
`p_w ∈ [1.84, 1.86]` D (our bar around the tabulated 1.85 D).
`water_pair_energy`: the energy `2 k_e p²/r³` of two aligned water dipoles 0.3 nm apart lies
between 6.0 and 6.3 times k_B T at 300 K.
-/

namespace WikiPhysics.ElectricDipoleMoment

noncomputable section

theorem origin_shift (q1 q2 r1 r2 a : ℝ) :
    q1 * (r1 - a) + q2 * (r2 - a) = (q1 * r1 + q2 * r2) - (q1 + q2) * a := by ring

theorem origin_shift_neutral (q r1 r2 a : ℝ) :
    q * (r1 - a) + (-q) * (r2 - a) = q * r1 + (-q) * r2 := by ring

theorem axis_potential (r d : ℝ) (h1 : r - d / 2 ≠ 0) (h2 : r + d / 2 ≠ 0) :
    1 / (r - d / 2) - 1 / (r + d / 2) = d / (r ^ 2 - d ^ 2 / 4) := by
  have h3 : r ^ 2 - d ^ 2 / 4 = (r - d / 2) * (r + d / 2) := by ring
  rw [h3, div_sub_div _ _ h1 h2, div_eq_div_iff (mul_ne_zero h1 h2) (mul_ne_zero h1 h2)]
  ring

theorem axis_potential_remainder (r d : ℝ) (hr : r ≠ 0) (h : r ^ 2 - d ^ 2 / 4 ≠ 0) :
    d / (r ^ 2 - d ^ 2 / 4) - d / r ^ 2 = d ^ 3 / (4 * r ^ 2 * (r ^ 2 - d ^ 2 / 4)) := by
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
  rw [div_sub_div _ _ h hr2, div_eq_div_iff (mul_ne_zero h hr2)
    (mul_ne_zero (mul_ne_zero (by norm_num) hr2) h)]
  ring

theorem energy_extremes (p E : ℝ) :
    -(p * E * Real.cos 0) = -(p * E) ∧ -(p * E * Real.cos (Real.pi / 2)) = 0 ∧
    -(p * E * Real.cos Real.pi) = p * E := by
  simp [Real.cos_pi_div_two, Real.cos_pi]

/-- the debye in C·m -/
def debye : ℝ := 1e-21 / c

theorem debye_SI : (3.33564e-30 : ℝ) < debye ∧ debye < 3.33565e-30 := by
  unfold debye c; norm_num

theorem water_separation : (0.0385e-9 : ℝ) < 1.85 * debye / e ∧ 1.85 * debye / e < 0.0386e-9 := by
  unfold debye c e; norm_num

theorem alignment_ratio : (0.00148 : ℝ) < 1.85 * debye * 1e6 / (kB * 300) ∧
    1.85 * debye * 1e6 / (kB * 300) < 0.00150 := by
  unfold debye c kB; norm_num

/-- Coulomb constant 1/(4πε₀) (input). -/
def ke : ℝ := 8.9875517862e9

/-- Water dipole moment in debye. -/
axiom p_w : ℝ
/-- Our bar around 1.85 D. -/
axiom p_w_bar : (1.84 : ℝ) ≤ p_w ∧ p_w ≤ 1.86

theorem water_pair_energy :
    (6.0 : ℝ) < 2 * ke * (p_w * debye) ^ 2 / (0.3e-9) ^ 3 / (kB * 300) ∧
    2 * ke * (p_w * debye) ^ 2 / (0.3e-9) ^ 3 / (kB * 300) < 6.3 := by
  obtain ⟨a, b⟩ := p_w_bar
  have s1 : (1.84 : ℝ) ^ 2 ≤ p_w ^ 2 := pow_le_pow_left₀ (by norm_num) a 2
  have s2 : p_w ^ 2 ≤ (1.86 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) b 2
  have e1 : 2 * ke * (p_w * debye) ^ 2 / (0.3e-9) ^ 3 / (kB * 300) =
      p_w ^ 2 * (2 * ke * debye ^ 2 / (0.3e-9) ^ 3 / (kB * 300)) := by ring
  rw [e1]
  have k1 : (1.78 : ℝ) < 2 * ke * debye ^ 2 / (0.3e-9) ^ 3 / (kB * 300) ∧
      2 * ke * debye ^ 2 / (0.3e-9) ^ 3 / (kB * 300) < 1.79 := by
    unfold ke debye c kB; norm_num
  obtain ⟨k1a, k1b⟩ := k1
  constructor <;> nlinarith

end

end WikiPhysics.ElectricDipoleMoment
