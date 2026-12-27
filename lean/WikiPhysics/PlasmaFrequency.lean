import WikiPhysics.Basic

/-!
# Plasma frequency (תדירות פלזמה)

Constants: exact `e`, `c`; `m_e = 9.1093837015e-31 kg`, `ε₀ = 8.8541878128e-12 F/m`
(CODATA 2018, from memory).

Exact derivations:
* `slab_oscillation`: `x(t) = A cos(ω_p t)` solves `ẍ = −ω_p² x`, the equation of motion of an
  electron slab displaced by x in the field `E = n e x/ε₀` when `ω_p² = n e²/(m ε₀)`;
  `slab_force`: `−e·(n e x/ε₀) = −m ω_p² x` for that `ω_p²`;
* `phase_group`: for `ω² = ω_p² + c²k²`, `v_p = ω/k` and `v_g = c²k/ω` multiply to `c²`;
* `critical_density`: `ω_p² = ω²` is equivalent to `n = ε₀ m ω²/e²`.

Numbers:
* `coef_8_98`: `f_p/√n = √(e²/(ε₀ m))/(2π)` lies in (8.97, 8.99) Hz·m^{3/2} (stated via squares);
* `sodium_wp`: `ω_p² = n e²/(ε₀ m)` for `n = 2.65e28 m⁻³` lies in `(9.18e15)², (9.19e15)²`;
* `sodium_lambda`: `λ_p = 2πc/ω_p ∈ (204.9, 205.3)` nm given those bounds;
* `nd_yag_critical`: `n_c` at 1.064 µm lies in (9.84, 9.86)×10²⁶ m⁻³.

Experiment (one axiom):
* `lambda_Na`: the ultraviolet transparency edge of sodium, about 210 nm (Wood 1933, from
  memory); the bar `[200, 215]` nm is **ours**. `sodium_within_error_bar`: the free-electron
  plasma wavelength (205 nm) lies inside it.
-/

namespace WikiPhysics.PlasmaFrequency

noncomputable section

theorem slab_oscillation (A w t : ℝ) :
    HasDerivAt (fun s => -A * w * Real.sin (w * s)) (-w ^ 2 * (A * Real.cos (w * t))) t ∧
    HasDerivAt (fun s => A * Real.cos (w * s)) (-A * w * Real.sin (w * t)) t := by
  have h1 : HasDerivAt (fun s => w * s) w t := by simpa using (hasDerivAt_id' t).const_mul w
  constructor
  · have h := (h1.sin).const_mul (-A * w)
    convert h using 1; ring
  · have h := (h1.cos).const_mul A
    convert h using 1; ring

theorem slab_force (n e x ε0 m : ℝ) (hε : ε0 ≠ 0) (hm : m ≠ 0) :
    -e * (n * e * x / ε0) = -m * (n * e ^ 2 / (m * ε0)) * x := by
  first | (field_simp; ring) | field_simp

theorem phase_group (w k c : ℝ) (hw : w ≠ 0) (hk : k ≠ 0) : (w / k) * (c ^ 2 * k / w) = c ^ 2 := by
  first | (field_simp; ring) | field_simp

theorem critical_density (n e m ε0 w : ℝ) (he : e ≠ 0) (hm : m ≠ 0) (hε : ε0 ≠ 0) :
    n * e ^ 2 / (ε0 * m) = w ^ 2 ↔ n = ε0 * m * w ^ 2 / e ^ 2 := by
  have h1 : ε0 * m ≠ 0 := mul_ne_zero hε hm
  have h2 : e ^ 2 ≠ 0 := pow_ne_zero 2 he
  rw [div_eq_iff h1, eq_div_iff h2]
  constructor <;> intro h <;> linarith

def eC : ℝ := 1.602176634e-19
def me : ℝ := 9.1093837015e-31
def eps0 : ℝ := 8.8541878128e-12

theorem coef_8_98 : (2 * Real.pi * 8.97) ^ 2 < eC ^ 2 / (eps0 * me) ∧
    eC ^ 2 / (eps0 * me) < (2 * Real.pi * 8.99) ^ 2 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have p0 := Real.pi_pos
  have s1 : (3.1415 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith
  have s2 : Real.pi ^ 2 < (3.1416 : ℝ) ^ 2 := by nlinarith
  unfold eC eps0 me
  constructor <;> nlinarith

theorem sodium_wp : (9.18e15 : ℝ) ^ 2 < 2.65e28 * eC ^ 2 / (eps0 * me) ∧
    2.65e28 * eC ^ 2 / (eps0 * me) < (9.19e15 : ℝ) ^ 2 := by
  unfold eC eps0 me; norm_num

theorem sodium_lambda (wp : ℝ) (h1 : 9.18e15 < wp) (h2 : wp < 9.19e15) :
    204.9e-9 < 2 * Real.pi * 299792458 / wp ∧ 2 * Real.pi * 299792458 / wp < 205.3e-9 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hp : 0 < wp := by linarith
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

theorem nd_yag_critical :
    (9.84e26 : ℝ) < eps0 * me * (2 * Real.pi * 299792458 / 1.064e-6) ^ 2 / eC ^ 2 ∧
    eps0 * me * (2 * Real.pi * 299792458 / 1.064e-6) ^ 2 / eC ^ 2 < 9.86e26 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have p0 := Real.pi_pos
  have s1 : (3.1415 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith
  have s2 : Real.pi ^ 2 < (3.1416 : ℝ) ^ 2 := by nlinarith
  have e : eps0 * me * (2 * Real.pi * 299792458 / 1.064e-6) ^ 2 / eC ^ 2
      = (eps0 * me * (2 * 299792458 / 1.064e-6) ^ 2 / eC ^ 2) * Real.pi ^ 2 := by ring
  rw [e]; unfold eps0 me eC
  constructor <;> norm_num <;> nlinarith

/-- UV transparency edge of sodium, metres. -/
axiom lambda_Na : ℝ
axiom lambda_Na_bar : (200e-9 : ℝ) ≤ lambda_Na ∧ lambda_Na ≤ 215e-9

theorem sodium_within_error_bar (wp : ℝ) (h1 : 9.18e15 < wp) (h2 : wp < 9.19e15) :
    200e-9 ≤ 2 * Real.pi * 299792458 / wp ∧ 2 * Real.pi * 299792458 / wp ≤ 215e-9 := by
  have := sodium_lambda wp h1 h2
  constructor <;> linarith

end

end WikiPhysics.PlasmaFrequency
