import WikiPhysics.Basic

/-!
# Larmor formula (נוסחת לרמור)

**No experimental axiom.** The article's numbers are evaluations of the formula with CODATA
values (quoted from memory, `r_e = 2.8179403262e-15 m`, `a₀ = 5.29177210903e-11 m`,
`m_e c² = 0.51099895 MeV`); the bending radius of LEP (3096 m) is a round literature value.

Exact derivations:
* `thomson_kink_power`: with the transverse field `E⊥ = q a sinθ/(4πε₀c²r)`, the flux
  `ε₀ c E⊥²` integrated with `∫ sin²θ dΩ = 8π/3` over a sphere of area `4πr²`-type measure
  `r² dΩ` gives `q²a²/(6πε₀c³)` (the algebra after the angular integral);
* `sphere_sin_sq`: `2π · (4/3) = 8π/3` (the angular integral, given `∫₀^π sin³θ dθ = 4/3`;
  the latter is not proved here);
* `electron_radius_form`: with `r_e = q²/(4πε₀ m c²)` the power is `(2/3) r_e m a²/c`;
* `collapse_rate`: from `P = (2/3) m c³ r_e³/r⁴` and `dE/dr = m c² r_e/(2r²)` the orbit
  shrinks as `dr/dt = −(4/3) c r_e²/r²`; `collapse_solution`: `r(t)³ = r₀³ − 4 c r_e² t`
  has `d(r³)/dt = −4 c r_e²`, the integrated form;
* `thomson_cross_section`: the ratio of the mean radiated power to the mean incident flux
  equals `(8π/3) r_e²`.

Numbers:
* `collapse_time`: `a₀³/(4 c r_e²) ∈ (1.55, 1.57)×10⁻¹¹ s`;
* `sigma_T_value`: `(8π/3) r_e² ∈ (6.652, 6.653)×10⁻²⁹ m²`;
* `C_gamma_value`: `4π r_e/(3 (m_e c²)³) ∈ (8.84, 8.85)×10⁻⁵ m/GeV³`, and
  `lep_loss`: `C_γ E⁴/ρ` at 100 GeV, ρ = 3096 m, is in (2.85, 2.87) GeV per turn;
* `tau_AL`: `2 r_e/(3c) ∈ (6.26, 6.27)×10⁻²⁴ s`.
-/

namespace WikiPhysics.LarmorFormula

noncomputable section

theorem thomson_kink_power (q a ε0 c : ℝ) (hε : ε0 ≠ 0) (hc : c ≠ 0) :
    ε0 * c * (q * a / (4 * Real.pi * ε0 * c ^ 2)) ^ 2 * (8 * Real.pi / 3)
      = q ^ 2 * a ^ 2 / (6 * Real.pi * ε0 * c ^ 3) := by
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  first | (field_simp; ring) | field_simp

theorem sphere_sin_sq : 2 * Real.pi * (4 / 3) = 8 * Real.pi / 3 := by ring

theorem electron_radius_form (q a ε0 c m : ℝ) (hε : ε0 ≠ 0) (hc : c ≠ 0) (hm : m ≠ 0) :
    q ^ 2 * a ^ 2 / (6 * Real.pi * ε0 * c ^ 3)
      = (2 / 3) * (q ^ 2 / (4 * Real.pi * ε0 * m * c ^ 2)) * m * a ^ 2 / c := by
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  first | (field_simp; ring) | field_simp

theorem collapse_rate (m c re r : ℝ) (hm : m ≠ 0) (hc : c ≠ 0) (hre : re ≠ 0) (hr : r ≠ 0) :
    -((2 / 3) * m * c ^ 3 * re ^ 3 / r ^ 4) / (m * c ^ 2 * re / (2 * r ^ 2))
      = -(4 / 3) * c * re ^ 2 / r ^ 2 := by
  first | (field_simp; ring) | field_simp

theorem collapse_solution (r0 c re t : ℝ) :
    HasDerivAt (fun s => r0 ^ 3 - 4 * c * re ^ 2 * s) (-(4 * c * re ^ 2)) t := by
  have h := ((hasDerivAt_id' t).const_mul (4 * c * re ^ 2)).const_sub (r0 ^ 3)
  convert h using 1
  ring

theorem thomson_cross_section (e E0 m ε0 c : ℝ) (he : e ≠ 0) (hE : E0 ≠ 0) (hm : m ≠ 0)
    (hε : ε0 ≠ 0) (hc : c ≠ 0) :
    (e ^ 2 * (e * E0 / m) ^ 2 / (6 * Real.pi * ε0 * c ^ 3) / 2) / (ε0 * c * E0 ^ 2 / 2)
      = 8 * Real.pi / 3 * (e ^ 2 / (4 * Real.pi * ε0 * m * c ^ 2)) ^ 2 := by
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  first | (field_simp; ring) | field_simp

def re : ℝ := 2.8179403262e-15
def cl : ℝ := 299792458
def a0 : ℝ := 5.29177210903e-11

theorem collapse_time : (1.55e-11 : ℝ) < a0 ^ 3 / (4 * cl * re ^ 2) ∧
    a0 ^ 3 / (4 * cl * re ^ 2) < 1.57e-11 := by
  unfold a0 cl re; norm_num

theorem sigma_T_value : (6.652e-29 : ℝ) < 8 * Real.pi / 3 * re ^ 2 ∧
    8 * Real.pi / 3 * re ^ 2 < 6.653e-29 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  unfold re
  constructor <;> nlinarith

theorem C_gamma_value : (8.84e-5 : ℝ) < 4 * Real.pi * re / (3 * 0.51099895e-3 ^ 3) ∧
    4 * Real.pi * re / (3 * 0.51099895e-3 ^ 3) < 8.85e-5 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hpos : (0 : ℝ) < 3 * 0.51099895e-3 ^ 3 := by norm_num
  unfold re
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

theorem lep_loss : (2.85 : ℝ) < 4 * Real.pi * re / (3 * 0.51099895e-3 ^ 3) * 100 ^ 4 / 3096 ∧
    4 * Real.pi * re / (3 * 0.51099895e-3 ^ 3) * 100 ^ 4 / 3096 < 2.87 := by
  have h := C_gamma_value
  constructor <;> nlinarith [h.1, h.2]

theorem tau_AL : (6.26e-24 : ℝ) < 2 * re / (3 * cl) ∧ 2 * re / (3 * cl) < 6.27e-24 := by
  unfold re cl; norm_num

end

end WikiPhysics.LarmorFormula
