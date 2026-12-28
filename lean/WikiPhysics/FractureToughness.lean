import WikiPhysics.Basic

/-!
# Fracture toughness (עמידות לשבר)

Exact statements:
* `griffith_stationary`, `griffith_max`: the energy `U(a) = 4aγ - πσ²a²/E` is stationary, and largest, at
  `a = 2Eγ/(πσ²)`; `griffith_K`: there `σ²πa = 2Eγ`;
* `glass_*`, `aluminium_*`: the worked numbers.

Experiment (one axiom):
* `K_Si` with `K_Si_bar`: toughness of silicon on the (111) plane, 0.83 to 1.0 MPa√m: the literature range after
  re-analysis quoted by Mueller, Žagar and Mortensen, J. Mater. Res. 32, 3617 (2017). It is a range of published
  measurements, not a statistical error bar.
* `ideal_outside_error_bar`: the ideal Griffith value from `2γ = 2.94 J/m²` (same paper) and `E' = 177 GPa` (**ours**:
  read off from the pairs of K and G ranges in the paper, 0.83²/3.9 and 1.0²/5.6) lies below the measured range.

Not checked here: the stress field at a crack tip, Irwin's relation, the thickness rule.
-/

namespace WikiPhysics.FractureToughness

noncomputable section

open Real

def U (E g s a : ℝ) : ℝ := 4 * a * g - π * s ^ 2 * a ^ 2 / E

def aCrit (E g s : ℝ) : ℝ := 2 * E * g / (π * s ^ 2)

theorem griffith_stationary (E g s : ℝ) (hE : E ≠ 0) (hs : s ≠ 0) :
    HasDerivAt (U E g s) 0 (aCrit E g s) := by
  have hp := Real.pi_ne_zero
  have h1 : HasDerivAt (fun a : ℝ => 4 * a * g) (4 * 1 * g) (aCrit E g s) :=
    ((hasDerivAt_id _).const_mul 4).mul_const g
  have h2 : HasDerivAt (fun a : ℝ => π * s ^ 2 * a ^ 2 / E) (π * s ^ 2 * (2 * aCrit E g s) / E) (aCrit E g s) := by
    have := ((hasDerivAt_pow 2 (aCrit E g s)).const_mul (π * s ^ 2)).div_const E
    simpa using this
  have h := h1.sub h2
  convert h using 1
  unfold aCrit
  field_simp
  ring

theorem griffith_max (E g s a : ℝ) (hE : 0 < E) (hs : s ≠ 0) : U E g s a ≤ U E g s (aCrit E g s) := by
  have hp := Real.pi_pos
  have key : U E g s (aCrit E g s) - U E g s a = π * s ^ 2 / E * (a - aCrit E g s) ^ 2 := by
    unfold U aCrit
    field_simp
    ring
  have : 0 ≤ π * s ^ 2 / E * (a - aCrit E g s) ^ 2 := by positivity
  linarith

theorem griffith_K (E g s : ℝ) (hs : s ≠ 0) : s ^ 2 * (π * aCrit E g s) = 2 * E * g := by
  have hp := Real.pi_ne_zero
  unfold aCrit
  field_simp

/-! ## Silicon -/

/-- MPa √m -/
axiom K_Si : ℝ
axiom K_Si_bar : (0.83 : ℝ) ≤ K_Si ∧ K_Si ≤ (1.0 : ℝ)

/-- ideal value: `K² = 2γ E'`, with K in MPa√m, so `K² = 2.94 * 177e9 / 1e12` -/
def K_ideal : ℝ := √(2.94 * 0.177)

theorem ideal_value : (0.72 : ℝ) < K_ideal ∧ K_ideal < (0.73 : ℝ) := by
  unfold K_ideal
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem ideal_outside_error_bar : K_ideal < K_Si := by
  have h1 := ideal_value.2
  have h2 := K_Si_bar.1
  have h3 : (0.73 : ℝ) < (0.83 : ℝ) := by norm_num
  linarith

theorem silicon_modulus : (0.176 : ℝ) < 0.83 ^ 2 / 3.9 ∧ (1.0 ^ 2 / 5.6 : ℝ) < (0.179 : ℝ) := by
  constructor <;> norm_num

/-! ## Worked numbers -/

/-- glass, edge crack of 1 mm: failure stress squared is `K²/(1.12² π a)`; between 11.8 and 12 MPa -/
theorem glass_scratch : (11.8 : ℝ) ^ 2 < 0.75 ^ 2 / (1.12 ^ 2 * (π * 0.001)) ∧
    0.75 ^ 2 / (1.12 ^ 2 * (π * 0.001)) < (12 : ℝ) ^ 2 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hp : (0 : ℝ) < 1.12 ^ 2 * (π * 0.001) := by positivity
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

/-- aluminium 7075 at 250 MPa: critical half length between 3.1 and 3.2 mm -/
theorem aluminium_crack : (3.1 : ℝ) < 1000 * ((25 / 250) ^ 2 / π) ∧ 1000 * ((25 / 250) ^ 2 / π) < (3.2 : ℝ) := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have e : (1000 : ℝ) * ((25 / 250) ^ 2 / π) = 10 / π := by ring
  rw [e]
  constructor
  · rw [lt_div_iff₀ Real.pi_pos]; linarith
  · rw [div_lt_iff₀ Real.pi_pos]; linarith

theorem thickness : (2.5 : ℝ) * (25 / 500) ^ 2 * 1000 = 6.25 ∧ (2.5 : ℝ) * (150 / 250) ^ 2 = 0.9 := by norm_num

theorem double_stress (K s : ℝ) (hs : s ≠ 0) : (K / (2 * s)) ^ 2 = (K / s) ^ 2 / 4 := by
  field_simp
  ring

end

end WikiPhysics.FractureToughness
