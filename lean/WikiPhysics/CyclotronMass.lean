import WikiPhysics.Basic

/-!
# Cyclotron mass (מסה ציקלוטרונית)

Experimental axioms: the longitudinal and transverse effective masses of the conduction
band of silicon from cyclotron resonance (Hensel, Hasegawa, Nakayama 1965):
`m_l = 0.9163 ± 0.0004 m_e`, `m_t = 0.1905 ± 0.0001 m_e`.
The derived cyclotron mass of the valleys perpendicular to `B ∥ [100]`, `√(m_t m_l)`, is
checked to lie in `(0.4175, 0.4181)` — **propagation only** (a formula evaluated inside the
bars of its inputs), not an independent prediction.

Exact statements:
* parabolic band `A(E) = 2π m E/ħ²` gives `m_c = (ħ²/2π) dA/dE = m`;
* elliptic cross-section: `m_c = √(m_x m_y)`;
* the ellipsoid formula `m_c = m_t √(m_l/(m_t sin²θ + m_l cos²θ))` reduces to `m_t` for
  `θ = 0` and to `√(m_t m_l)` for `θ = 90°`;
* graphene `A = π E²/(ħ v)²` gives `m_c = E/v²`;
* the cyclotron frequency of GaAs (`m* = 0.067 m_e`) at 1 T: between 417.7 and 417.9 GHz.
-/

namespace WikiPhysics.CyclotronMass

open WikiPhysics Real

theorem parabolic (ħ m : ℝ) (hħ : ħ ≠ 0) :
    ħ ^ 2 / (2 * π) * (2 * π * m / ħ ^ 2) = m := by
  have hp := Real.pi_pos
  field_simp

theorem elliptic (ħ mx my : ℝ) (hħ : ħ ≠ 0) :
    ħ ^ 2 / (2 * π) * (2 * π * Real.sqrt (mx * my) / ħ ^ 2) = Real.sqrt (mx * my) := by
  have hp := Real.pi_pos
  field_simp

/-- Graphene: `dA/dE = 2π E/(ħ v)²`, so `m_c = E/v²`. -/
theorem graphene (ħ v E : ℝ) (hħ : ħ ≠ 0) (hv : v ≠ 0) :
    ħ ^ 2 / (2 * π) * (2 * π * E / (ħ * v) ^ 2) = E / v ^ 2 := by
  have hp := Real.pi_pos
  field_simp

noncomputable def mc_ell (ml mt c2 : ℝ) : ℝ := mt * Real.sqrt (ml / (mt * (1 - c2) + ml * c2))

theorem along_axis (ml mt : ℝ) (hml : 0 < ml) (hmt : 0 < mt) : mc_ell ml mt 1 = mt := by
  unfold mc_ell
  have : ml / (mt * (1 - 1) + ml * 1) = 1 := by
    rw [show mt * (1 - 1) + ml * 1 = ml by ring]; exact div_self hml.ne'
  rw [this, Real.sqrt_one, mul_one]

theorem perpendicular (ml mt : ℝ) (hml : 0 < ml) (hmt : 0 < mt) :
    mc_ell ml mt 0 = Real.sqrt (mt * ml) := by
  unfold mc_ell
  have h1 : ml / (mt * (1 - 0) + ml * 0) = ml / mt := by ring_nf
  rw [h1]
  have h2 : mt * ml = mt ^ 2 * (ml / mt) := by
    first
    | (field_simp; ring)
    | field_simp
  rw [h2, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hmt.le]

axiom ml_Si : ℝ
axiom ml_Si_bar : (0.9163 - 0.0004:ℝ) ≤ ml_Si ∧ ml_Si ≤ 0.9163 + 0.0004
axiom mt_Si : ℝ
axiom mt_Si_bar : (0.1905 - 0.0001:ℝ) ≤ mt_Si ∧ mt_Si ≤ 0.1905 + 0.0001

theorem si_perp_valleys : (0.4175:ℝ) < Real.sqrt (mt_Si * ml_Si) ∧ Real.sqrt (mt_Si * ml_Si) < 0.4181 := by
  have a := ml_Si_bar
  have b := mt_Si_bar
  constructor
  · rw [Real.lt_sqrt (by norm_num)]
    nlinarith [mul_le_mul b.1 a.1 (by norm_num) (by linarith [b.1])]
  · rw [Real.sqrt_lt' (by norm_num)]
    nlinarith [mul_le_mul b.2 a.2 (by linarith [a.1]) (by norm_num)]

/-- GaAs, `m* = 0.067 m_e`, `B = 1 T`: `f = eB/(2π m*)`. -/
noncomputable def f_GaAs : ℝ := e * 1 / (2 * π * (0.067 * m_e))

theorem f_GaAs_value : (4.177e11:ℝ) < f_GaAs ∧ f_GaAs < 4.179e11 := by
  unfold f_GaAs e
  have hm := m_e_bar
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hpos : 0 < 2 * π * (0.067 * m_e) := by
    have : 0 < m_e := by linarith [hm.1]
    positivity
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith [mul_le_mul_of_nonneg_left hm.2 (by linarith : (0:ℝ) ≤ π)]
  · rw [div_lt_iff₀ hpos]; nlinarith [mul_le_mul_of_nonneg_left hm.1 (by linarith : (0:ℝ) ≤ π)]

end WikiPhysics.CyclotronMass
