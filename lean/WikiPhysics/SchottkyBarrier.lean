import Mathlib

/-!
# Schottky barrier (מחסום שוטקי)

What is checked:
* `schottky_mott_excluded`: with the axioms below, the Schottky–Mott prediction
  `Φ_m − χ` for gold on n-type silicon exceeds the measured barrier by more than 0.2 eV, so
  the rule is excluded for this contact (Fermi-level pinning).
* `depletion_width`: for `N_D = 1e22 m⁻³`, `V_bi = 0.595 V`, `ε_s = 11.7 ε₀`,
  `W² = 2ε_sV/(qN)` lies between `(0.277 μm)²` and `(0.278 μm)²`.
* `max_field`, `capacitance`: `E_max = qNW/ε_s` between 4.28e6 and 4.31e6 V/m and
  `ε_s/W` between 3.72e-4 and 3.75e-4 F/m² for `W` in that range.
* `reverse_scaling`: `√(5.595/0.595)` lies between 3.06 and 3.07.
* `richardson_free`: `4π q m k²/h³` lies between 1.20e6 and 1.21e6 A m⁻² K⁻² (exact SI).
* `image_force_peak`: the maximum of `−a/x − b x` is at `x² = a/b`, and
  `image_force_value`: `4·(q²/(16πε))·(qE) = q²·(qE/(4πε))`, i.e. `ΔΦ = √(qE/(4πε))` in volts.
* `image_force_number`: for `E = 4.289e6 V/m`, `qE/(4π ε_s)` lies between `0.0229²` and
  `0.0231²` V².
* `zero_bias`: `J_s (e^{0} − 1) = 0`.

**Experimental axioms (our bars).** `gold_work_function`: Φ_m(Au) between 5.1 and 5.47 eV,
spanning the spread of literature values; `au_nsi_barrier`: the measured Au/n-Si barrier height
between 0.75 and 0.85 eV, around the commonly quoted 0.80 eV. Both bars are ours, not published
uncertainties. The silicon electron affinity 4.05 eV, N_c = 2.8e19 cm⁻³ and A* = 112 are inputs.

Not checked: the Poisson-equation integration, the thermionic-emission derivation, the
exponential factors (`e^{−30.95}` etc.), Bardeen's surface-state model and the figure.
-/

namespace WikiPhysics.SchottkyBarrier

noncomputable section

/-- Work function of gold (eV); our bar. -/
axiom phiAu : ℝ
axiom gold_work_function : (5.1 : ℝ) < phiAu ∧ phiAu < (5.47 : ℝ)

/-- Measured Schottky barrier height of Au on n-Si (eV); our bar. -/
axiom phiB : ℝ
axiom au_nsi_barrier : (0.75 : ℝ) < phiB ∧ phiB < (0.85 : ℝ)

/-- Electron affinity of silicon (eV), input. -/
def chiSi : ℝ := 4.05

theorem schottky_mott_excluded : phiAu - chiSi > phiB + 0.2 := by
  obtain ⟨h1, _⟩ := gold_work_function
  obtain ⟨_, h4⟩ := au_nsi_barrier
  unfold chiSi
  linarith

def qe : ℝ := 1.602176634e-19
def epsSi : ℝ := 11.7 * 8.8541878128e-12

theorem depletion_width :
    (0.277e-6 : ℝ) ^ 2 < 2 * epsSi * 0.595 / (qe * 1e22) ∧
      2 * epsSi * 0.595 / (qe * 1e22) < (0.278e-6 : ℝ) ^ 2 := by
  unfold epsSi qe
  constructor <;> norm_num

theorem max_field (W : ℝ) (h1 : (0.277e-6 : ℝ) < W) (h2 : W < 0.278e-6) :
    (4.28e6 : ℝ) < qe * 1e22 * W / epsSi ∧ qe * 1e22 * W / epsSi < (4.31e6 : ℝ) := by
  unfold qe epsSi
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith

theorem capacitance (W : ℝ) (h1 : (0.277e-6 : ℝ) < W) (h2 : W < 0.278e-6) :
    (3.72e-4 : ℝ) < epsSi / W ∧ epsSi / W < (3.75e-4 : ℝ) := by
  unfold epsSi
  have hW : 0 < W := by linarith
  constructor
  · rw [lt_div_iff₀ hW]; nlinarith
  · rw [div_lt_iff₀ hW]; nlinarith

theorem reverse_scaling :
    (3.06 : ℝ) < Real.sqrt (5.595 / 0.595) ∧ Real.sqrt (5.595 / 0.595) < (3.07 : ℝ) := by
  constructor
  · rw [show (3.06 : ℝ) = Real.sqrt (3.06 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [show (3.07 : ℝ) = Real.sqrt (3.07 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

theorem richardson_free :
    (1.20e6 : ℝ) < 4 * Real.pi * qe * 9.1093837015e-31 * 1.380649e-23 ^ 2 / 6.62607015e-34 ^ 3 ∧
      4 * Real.pi * qe * 9.1093837015e-31 * 1.380649e-23 ^ 2 / 6.62607015e-34 ^ 3 < (1.21e6 : ℝ) := by
  unfold qe
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have e : 4 * Real.pi * 1.602176634e-19 * 9.1093837015e-31 * 1.380649e-23 ^ 2 / 6.62607015e-34 ^ 3
      = Real.pi * (4 * 1.602176634e-19 * 9.1093837015e-31 * 1.380649e-23 ^ 2 / 6.62607015e-34 ^ 3) := by
    ring
  rw [e]
  constructor <;> nlinarith

theorem image_force_peak (a b x : ℝ) (ha : 0 < a) (hb : 0 < b) (hx : 0 < x)
    (hd : a / x ^ 2 - b = 0) : x ^ 2 = a / b := by
  have hx2 : x ^ 2 ≠ 0 := by positivity
  have hb' : b ≠ 0 := ne_of_gt hb
  have h1 : a / x ^ 2 = b := by linarith
  rw [div_eq_iff hx2] at h1
  rw [eq_div_iff hb', h1]
  ring

theorem image_force_value (q E ε : ℝ) (hε : ε ≠ 0) :
    4 * (q ^ 2 / (16 * Real.pi * ε)) * (q * E) = q ^ 2 * (q * E / (4 * Real.pi * ε)) := by
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  first | (field_simp; ring) | field_simp

theorem image_force_number :
    (0.0229 : ℝ) ^ 2 < qe * 4.289e6 / (4 * Real.pi * epsSi) ∧
      qe * 4.289e6 / (4 * Real.pi * epsSi) < (0.0231 : ℝ) ^ 2 := by
  unfold qe epsSi
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hp : 0 < 4 * Real.pi * (11.7 * 8.8541878128e-12) := by positivity
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

theorem zero_bias (Js : ℝ) : Js * (Real.exp 0 - 1) = 0 := by simp

end

end WikiPhysics.SchottkyBarrier
