import WikiPhysics.Basic

/-!
# High-pressure physics (פיזיקה של לחצים גבוהים)

**Axiom:** pressure at the centre of the Earth, `364 ± 4 GPa`. The central value is that of the seismic reference
model PREM; the 1 % bar is **ours**, not published.
* `uniform_earth_excluded`: a uniform Earth gives `3GM²/(8πR⁴)`, about 172 GPa, outside the bar;
* `two_layer_bounds`: a uniform mantle on a uniform core gives 123–125 GPa at the core boundary and 327–329 GPa at the
  centre: much closer, and `two_layer_still_low` shows that it is still below the bar (compression of the core is missing).
G, M, R, the core radius and the mean densities are rounded inputs.

Worked numbers: PV work per atom, graphite–diamond equilibrium with constant volumes, force on an anvil tip,
Murnaghan compression at 136 GPa, and the shock (Hugoniot) example for copper.
`hugoniot_pressure` and `hugoniot_energy` derive the jump relations from conservation of mass, momentum and energy;
`murnaghan_solves` checks that the Murnaghan pressure has bulk modulus `K₀ + K' P` (for exponent 4).

Not checked: superconducting temperatures, record pressures, and the figure.
-/

namespace WikiPhysics.HighPressurePhysics

open WikiPhysics

noncomputable section

axiom centre : ℝ
/-- GPa; the bar is ours -/
axiom centre_measured : (pm 364 4).mem centre

def G : ℝ := 6.674e-11
def M : ℝ := 5.972e24
def Re : ℝ := 6.371e6
def Rc : ℝ := 3.48e6
def rhoC : ℝ := 1.099e4
def rhoM : ℝ := 4.446e3

/-- uniform Earth, GPa -/
def uniform : ℝ := 3 * G * M ^ 2 / (8 * Real.pi * Re ^ 4) / 1e9

theorem uniform_bounds : (170 : ℝ) < uniform ∧ uniform < (173 : ℝ) := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hp : (0 : ℝ) < Real.pi := Real.pi_pos
  have e : uniform = (3 * G * M ^ 2 / (8 * Re ^ 4) / 1e9) / Real.pi := by
    unfold uniform Re; field_simp
  rw [e]
  unfold G M Re
  constructor
  · rw [lt_div_iff₀ hp]; norm_num; linarith
  · rw [div_lt_iff₀ hp]; norm_num; linarith

theorem uniform_earth_excluded : uniform < centre := by
  obtain ⟨h1, _⟩ := centre_measured
  have h1' : (364 : ℝ) - 4 ≤ centre := h1
  linarith [uniform_bounds.2]

/-- pressure at the core boundary divided by `π`, GPa -/
def cmbCoef : ℝ := 4 / 3 * G * rhoM * ((rhoC - rhoM) * Rc ^ 3 * (1 / Rc - 1 / Re) + rhoM * (Re ^ 2 - Rc ^ 2) / 2) / 1e9
/-- pressure drop across the core divided by `π`, GPa -/
def coreCoef : ℝ := 2 / 3 * G * rhoC ^ 2 * Rc ^ 2 / 1e9

lemma cmbCoef_bounds : (39.2 : ℝ) < cmbCoef ∧ cmbCoef < (39.4 : ℝ) := by
  unfold cmbCoef G rhoM rhoC Rc Re; constructor <;> norm_num

lemma coreCoef_bounds : (65.0 : ℝ) < coreCoef ∧ coreCoef < (65.2 : ℝ) := by
  unfold coreCoef G rhoC Rc; constructor <;> norm_num

theorem two_layer_bounds : (123 : ℝ) < Real.pi * cmbCoef ∧ Real.pi * cmbCoef < (125 : ℝ) ∧
    (327 : ℝ) < Real.pi * (cmbCoef + coreCoef) ∧ Real.pi * (cmbCoef + coreCoef) < (329 : ℝ) := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  obtain ⟨a, b⟩ := cmbCoef_bounds
  obtain ⟨c, d⟩ := coreCoef_bounds
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

theorem two_layer_still_low : Real.pi * (cmbCoef + coreCoef) < centre := by
  obtain ⟨h1, _⟩ := centre_measured
  have h1' : (364 : ℝ) - 4 ≤ centre := h1
  linarith [two_layer_bounds.2.2.2]

/-- 100 GPa times 10 Å³, in eV; and one atmosphere times the same volume -/
theorem pv_work : (6.24 : ℝ) < 100e9 * 10e-30 / 1.602176634e-19 ∧ 100e9 * 10e-30 / 1.602176634e-19 < (6.25 : ℝ) := by
  constructor <;> norm_num

/-- equilibrium of graphite and diamond, GPa -/
theorem diamond_pressure : (1.53 : ℝ) < 2900 / ((5.298 - 3.417) * 1e-6) / 1e9 ∧
    2900 / ((5.298 - 3.417) * 1e-6) / 1e9 < (1.55 : ℝ) := by
  constructor <;> norm_num

/-- 300 GPa on a tip of diameter 0.05 mm, N -/
theorem anvil_force : (588 : ℝ) < 300e9 * (Real.pi * 25e-6 ^ 2) ∧ 300e9 * (Real.pi * 25e-6 ^ 2) < (590 : ℝ) := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  constructor <;> norm_num <;> linarith

/-- if `x⁴ = 1 + 4·136/160` with `x > 0` then `1/x` is between 0.690 and 0.691 -/
theorem murnaghan_example (x : ℝ) (hx : 0 < x) (h : x ^ 4 = 1 + 4 * 136 / 160) :
    (0.690 : ℝ) < 1 / x ∧ 1 / x < (0.691 : ℝ) := by
  have h' : x ^ 4 = (4.4 : ℝ) := by rw [h]; norm_num
  have u : x < (1.4490 : ℝ) := by
    by_contra hc
    push_neg at hc
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1.4490) hc 4
    rw [h'] at this; norm_num at this
  have l : (1.4475 : ℝ) < x := by
    by_contra hc
    push_neg at hc
    have := pow_le_pow_left₀ hx.le hc 4
    rw [h'] at this; norm_num at this
  constructor
  · rw [lt_div_iff₀ hx]; linarith
  · rw [div_lt_iff₀ hx]; linarith

/-- `P(y) = K₀/4 (y⁴ − 1)` with `y = V₀/V` obeys `y dP/dy = K₀ + 4P` -/
theorem murnaghan_solves (K y : ℝ) :
    HasDerivAt (fun y : ℝ => K / 4 * (y ^ 4 - 1)) (K * y ^ 3) y ∧
      y * (K * y ^ 3) = K + 4 * (K / 4 * (y ^ 4 - 1)) := by
  constructor
  · have h := ((hasDerivAt_pow 4 y).sub_const 1).const_mul (K / 4)
    convert h using 1
    norm_num; ring
  · ring

/-- mass `ρ₀ U = ρ (U − u)` gives the compression -/
theorem hugoniot_mass (r0 r U u : ℝ) (hu : U - u ≠ 0) (h : r0 * U = r * (U - u)) : r = r0 * U / (U - u) := by
  rw [eq_div_iff hu]; linarith

/-- momentum gained per unit area and time equals the pressure -/
theorem hugoniot_pressure (P r0 U u t : ℝ) (ht : t ≠ 0) (h : P * t = (r0 * U * t) * u) : P = r0 * U * u := by
  have : (P - r0 * U * u) * t = 0 := by linarith
  rcases mul_eq_zero.mp this with h | h
  · linarith
  · exact absurd h ht

/-- energy: work `P u` = internal + kinetic energy of the mass `ρ₀ U`, so the internal gain per kg is `u²/2` -/
theorem hugoniot_energy (P r0 U u E : ℝ) (hm : r0 * U ≠ 0) (hP : P = r0 * U * u)
    (h : P * u = r0 * U * (E + u ^ 2 / 2)) : E = u ^ 2 / 2 := by
  subst hP
  have : r0 * U * (u ^ 2 - (E + u ^ 2 / 2)) = 0 := by linarith
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h hm
  · linarith

theorem copper_shock : (3.94 + 1.489 * 2 : ℝ) = 6.918 ∧
    (123.5 : ℝ) < 8930 * 6918 * 2000 / 1e9 ∧ 8930 * 6918 * 2000 / 1e9 < (123.6 : ℝ) ∧
    (1.406 : ℝ) < 6.918 / (6.918 - 2) ∧ 6.918 / (6.918 - 2) < (1.407 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

end

end WikiPhysics.HighPressurePhysics
