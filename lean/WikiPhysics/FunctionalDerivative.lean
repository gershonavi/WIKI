import WikiPhysics.Basic

/-!
# Functional derivative (נגזרת פונקציונלית)

Discrete versions (spacing `h`) are exact derivatives:
* `square`: `F = h Σ ρ_i²` gives `2ρ_i`; `dirichlet`: the stretching energy gives minus the second difference;
* `heat_step`: one descent step of the worked example, with the energies 16 and 2.
Hydrogen (atomic units), density `ρ = e^{−2r}/π`:
* `weizsacker_exact`: the von Weizsäcker integrand equals `ρ/2` (so the kinetic energy is ½);
* `weizsacker_potential`: its functional derivative plus `−1/r` is the constant `−½`;
* `thomas_fermi_misses_hydrogen`: `T_TF³ = C_F³ (4·0.054)³/π²` lies between 0.289³ and 0.290³, far from ½.
`source`: `d/dJ e^{Jφ} = φ e^{Jφ}`; `second_variation`: the sign for the oscillator.

No experimental axiom: the comparison is between approximate functionals and an exact solution.
Not checked: the radial integral ∫ r² e^{−10r/3} dr = 0.054, the general formula with integration by parts, field theory.
-/

namespace WikiPhysics.FunctionalDerivative

noncomputable section

open Real

theorem square (h r c : ℝ) (hh : h ≠ 0) :
    HasDerivAt (fun x : ℝ => h * (x ^ 2 + c) * (1 / h)) (2 * r) r := by
  have h1 : HasDerivAt (fun x : ℝ => x ^ 2 + c) (2 * r) r := by
    simpa using (hasDerivAt_pow 2 r).add_const c
  convert (h1.const_mul h).mul_const (1 / h) using 1
  field_simp

theorem numbers : (0.5 * (1 ^ 2 + 2 ^ 2 + 3 ^ 2 + 1 ^ 2) : ℝ) = 7.5 ∧ (2 * 0.5 * 3 / 0.5 : ℝ) = 6 := by norm_num

/-- terms of the stretching energy that contain the middle value -/
theorem dirichlet (h a b x : ℝ) (hh : h ≠ 0) :
    HasDerivAt (fun x : ℝ => (1 / h) * (1 / (2 * h) * ((x - a) ^ 2 + (b - x) ^ 2))) (-(b - 2 * x + a) / h ^ 2) x := by
  have h1 : HasDerivAt (fun x : ℝ => (x - a) ^ 2) (2 * (x - a)) x := by
    simpa using ((hasDerivAt_id x).sub_const a).pow 2
  have h2 : HasDerivAt (fun x : ℝ => (b - x) ^ 2) (-(2 * (b - x))) x := by
    simpa using ((hasDerivAt_id x).const_sub b).pow 2
  convert ((h1.add h2).const_mul (1 / (2 * h))).const_mul (1 / h) using 1
  field_simp
  ring

theorem heat_step : (0 + 0.25 * (4 - 2 * 0 + 0) : ℝ) = 1 ∧ (4 + 0.25 * (0 - 2 * 4 + 0) : ℝ) = 2 ∧
    (1 / 2 * ((0 - 0) ^ 2 + (4 - 0) ^ 2 + (0 - 4) ^ 2 + (0 - 0) ^ 2) : ℝ) = 16 ∧
    (1 / 2 * ((1 - 0) ^ 2 + (2 - 1) ^ 2 + (1 - 2) ^ 2 + (0 - 1) ^ 2) : ℝ) = 2 := by norm_num

theorem weizsacker_exact (ρ : ℝ) (h : ρ ≠ 0) : 1 / 8 * ((2 * ρ) ^ 2 / ρ) = ρ / 2 := by
  field_simp
  try ring

/-- `∇²ρ = ρ'' + (2/r) ρ' = 4ρ − (4/r) ρ` -/
theorem weizsacker_potential (ρ r : ℝ) (h : ρ ≠ 0) (hr : r ≠ 0) :
    1 / 8 * ((2 * ρ) ^ 2 / ρ ^ 2) - 1 / 4 * ((4 * ρ + 2 / r * (-(2 * ρ))) / ρ) + -(1 / r) = -(1 / 2) := by
  field_simp
  ring

/-- `C_F³ = (3/10)³ (3π²)²` -/
def cf3 : ℝ := (3 / 10) ^ 3 * (3 * π ^ 2) ^ 2

theorem radial : (2 / (10 / 3) ^ 3 : ℝ) = 0.054 := by norm_num

theorem thomas_fermi_misses_hydrogen : (0.289 : ℝ) ^ 3 < cf3 * (4 * 0.054) ^ 3 / π ^ 2 ∧
    cf3 * (4 * 0.054) ^ 3 / π ^ 2 < (0.290 : ℝ) ^ 3 := by
  have a := Real.pi_gt_d4
  have b := Real.pi_lt_d4
  have s1 : (9.869 : ℝ) < π ^ 2 := by nlinarith
  have s2 : π ^ 2 < (9.870 : ℝ) := by nlinarith
  have hp : π ≠ 0 := Real.pi_ne_zero
  have e : cf3 * (4 * 0.054) ^ 3 / π ^ 2 = (3 / 10) ^ 3 * 9 * (4 * 0.054) ^ 3 * π ^ 2 := by
    unfold cf3
    field_simp
    try ring
  rw [e]
  constructor <;> linarith

theorem cF_value : (2.871 : ℝ) ^ 3 < cf3 ∧ cf3 < (2.872 : ℝ) ^ 3 := by
  have a := Real.pi_gt_d6
  have b := Real.pi_lt_d6
  have s1 : (9.8696 : ℝ) < π ^ 2 := by nlinarith
  have s2 : π ^ 2 < (9.8697 : ℝ) := by nlinarith
  unfold cf3
  constructor <;> nlinarith

theorem beam : (1 / 24 * ((1 / 2) ^ 4 - 2 * (1 / 2) ^ 3 + 1 / 2) : ℝ) = 5 / 384 := by norm_num

theorem source (φ J : ℝ) : HasDerivAt (fun J : ℝ => exp (J * φ)) (φ * exp (J * φ)) J := by
  have h0 : HasDerivAt (fun J : ℝ => J * φ) φ J := by simpa using (hasDerivAt_id J).mul_const φ
  convert h0.exp using 1; ring

theorem second_variation (m w T : ℝ) (hm : 0 < m) (hw : 0 < w) (hT : 0 < T) (h : T < π / w) :
    0 < m * ((π / T) ^ 2 - w ^ 2) := by
  have h1 : w < π / T := by
    rw [lt_div_iff₀ hw] at h
    rw [lt_div_iff₀ hT]
    linarith
  have h2 : w ^ 2 < (π / T) ^ 2 := by gcongr
  exact mul_pos hm (by linarith)

end

end WikiPhysics.FunctionalDerivative
