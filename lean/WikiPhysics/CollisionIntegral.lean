import WikiPhysics.Basic

/-!
# The collision integral (אינטגרל ההתנגשויות)

* **Experimental axiom.** Viscosity of nitrogen at 0 °C and 1 atm, `η = 16.6 ± 0.2 μPa s`. The
  value is the commonly quoted one, recalled from memory; the bar is **ours**, not a published
  uncertainty.
* **Kinematics (exact).** Hard-sphere collision rule `v' = v - s ê`, `v₁' = v₁ + s ê` with
  `s = (v - v₁)·ê`, `|ê| = 1`: momentum (`momentum_conservation`) and kinetic energy
  (`energy_conservation`) are conserved; the worked numbers `(3,0,0) → (1.92,-1.44,0) + (1.08,1.44,0)`
  are checked (`worked_collision`).
* **Cross section.** `b = d cos(χ/2)`, `|db/dχ| = (d/2) sin(χ/2)` give `dσ/dΩ = d²/4`
  (`hard_sphere_dsigma`, using `sin χ = 2 sin(χ/2) cos(χ/2)`); `4π · d²/4 = π d²`.
* **Relative speed.** `√(2X) = √2 √X` (`sqrt_two_factor`), the origin of `√2` in `λ`.
* **BGK.** `f(t) = f₀ + (f(0) - f₀) e^(-t/τ)` solves `∂f/∂t = -(f - f₀)/τ` (`bgk_solution`).
* **Detailed balance examples.** Maxwellian: `e^(-2.25) e^(-2.25) = e^0 e^(-4.5)`; the non-Maxwellian
  `e^(-|v|)` gives `e^(-3) < e^0 e^(-√4.5)` (`non_maxwell_gain_exceeds_loss`).
* **Nitrogen at 0 °C, 1 atm** (`d = 3.7 Å` and `m = 28.0134 u` are inputs):
  `n ∈ (2.6867, 2.6869) × 10²⁵ m⁻³`; `√2 π ∈ (4.44286, 4.44291)`;
  `λ = k_B T/(√2 π d² p) ∈ (6.11, 6.13) × 10⁻⁸ m`; `v̄ ∈ (454.3, 454.4) m/s`;
  `ν = v̄/λ ∈ (7.40, 7.45) × 10⁹ s⁻¹`; Chapman–Enskog `η = 5/(16 d²) √(m k_B T/π) ∈
  (1.7056, 1.7059) × 10⁻⁵ Pa s`. `chapman_enskog_within_5_percent` proves this is within 5 % of
  the measured value; it is **not** inside the bar (the prediction is about 3 % high), and since
  `d` is usually fitted to viscosity this is a consistency check, not an independent prediction.
  The elementary estimate `m v̄/(3√2 π d²)` (below `1.2 × 10⁻⁵`) is excluded by the bar
  (`elementary_excluded`).
* **Not checked.** The derivation of the gain and loss terms (counting argument, Liouville and
  micro-reversibility), the symmetrisation proof of the conservation laws, and `η = pτ` in BGK.
-/

namespace WikiPhysics.CollisionIntegral
open WikiPhysics

noncomputable section

/-! ## Kinematics of a hard-sphere collision -/

theorem momentum_conservation (v w s n : ℝ) : (v - s * n) + (w + s * n) = v + w := by ring

theorem energy_conservation (v1 v2 v3 w1 w2 w3 n1 n2 n3 s : ℝ)
    (hn : n1 ^ 2 + n2 ^ 2 + n3 ^ 2 = 1)
    (hs : s = (v1 - w1) * n1 + (v2 - w2) * n2 + (v3 - w3) * n3) :
    (v1 - s * n1) ^ 2 + (v2 - s * n2) ^ 2 + (v3 - s * n3) ^ 2 +
      ((w1 + s * n1) ^ 2 + (w2 + s * n2) ^ 2 + (w3 + s * n3) ^ 2) =
      v1 ^ 2 + v2 ^ 2 + v3 ^ 2 + (w1 ^ 2 + w2 ^ 2 + w3 ^ 2) := by
  linear_combination (2 * s ^ 2) * hn + (2 * s) * hs

theorem worked_collision :
    (3 : ℝ) - 1.8 * 0.6 = 1.92 ∧ (0 : ℝ) - 1.8 * 0.8 = -1.44 ∧
    (1.92 : ℝ) ^ 2 + 1.44 ^ 2 + 1.08 ^ 2 + 1.44 ^ 2 = 3 ^ 2 ∧
    (1.92 : ℝ) * 1.08 + (-1.44) * 1.44 = 0 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-! ## Hard-sphere cross section -/

theorem hard_sphere_dsigma (d x : ℝ) (hs : Real.sin x ≠ 0) (hc : Real.cos x ≠ 0) :
    (d * Real.cos x) * (d / 2 * Real.sin x) / Real.sin (2 * x) = d ^ 2 / 4 := by
  rw [Real.sin_two_mul]
  first | (field_simp; ring) | field_simp

theorem total_cross_section (d : ℝ) : 4 * Real.pi * (d ^ 2 / 4) = Real.pi * d ^ 2 := by ring

theorem sqrt_two_factor (X : ℝ) : Real.sqrt (2 * X) = Real.sqrt 2 * Real.sqrt X :=
  Real.sqrt_mul (by norm_num) X

/-! ## Relaxation-time approximation -/

theorem bgk_solution (f0 fi τ t : ℝ) (hτ : τ ≠ 0) :
    HasDerivAt (fun s => f0 + (fi - f0) * Real.exp (-(s / τ)))
      (-((f0 + (fi - f0) * Real.exp (-(t / τ))) - f0) / τ) t := by
  have h1 : HasDerivAt (fun s => -(s / τ)) (-(1 / τ)) t := ((hasDerivAt_id' t).div_const τ).neg
  have h2 := (h1.exp.const_mul (fi - f0)).const_add f0
  convert h2 using 1
  first | (field_simp; ring) | field_simp | ring

/-! ## Detailed balance examples -/

theorem maxwell_balance :
    Real.exp (-2.25) * Real.exp (-2.25) = Real.exp 0 * Real.exp (-4.5) := by
  rw [← Real.exp_add, ← Real.exp_add]; norm_num

theorem non_maxwell_gain_exceeds_loss :
    Real.exp (-1.5) * Real.exp (-1.5) < Real.exp (-0) * Real.exp (-Real.sqrt 4.5) := by
  rw [← Real.exp_add, ← Real.exp_add]
  apply Real.exp_lt_exp.mpr
  have : Real.sqrt 4.5 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

/-! ## Nitrogen at 0 °C and 1 atm -/

def Tn : ℝ := 273.15
def pn : ℝ := 101325
def dN : ℝ := 3.7e-10
def mN : ℝ := 28.0134 * 1.66053906892e-27

theorem n_bounds : (2.6867e25 : ℝ) < pn / (kB * Tn) ∧ pn / (kB * Tn) < 2.6869e25 := by
  unfold pn kB Tn
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

theorem sqrt2_bounds : (1.41421 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 1.41422 := by
  constructor
  · exact Real.lt_sqrt_of_sq_lt (by norm_num)
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem sqrt2pi_bounds : (4.44286 : ℝ) < Real.sqrt 2 * Real.pi ∧ Real.sqrt 2 * Real.pi < 4.44291 := by
  obtain ⟨a, b⟩ := sqrt2_bounds
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  constructor
  · have := mul_lt_mul'' a p1 (by norm_num) (by norm_num)
    linarith
  · have := mul_lt_mul'' b p2 (by positivity) Real.pi_pos.le
    linarith

/-- `λ = k_B T / (√2 π d² p)`. -/
def lam : ℝ := kB * Tn / (dN ^ 2 * pn) / (Real.sqrt 2 * Real.pi)

theorem K_bounds : (2.71871e-7 : ℝ) < kB * Tn / (dN ^ 2 * pn) ∧ kB * Tn / (dN ^ 2 * pn) < 2.71873e-7 := by
  unfold kB Tn dN pn
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

theorem lam_bounds : (6.11e-8 : ℝ) < lam ∧ lam < 6.13e-8 := by
  obtain ⟨k1, k2⟩ := K_bounds
  obtain ⟨s1, s2⟩ := sqrt2pi_bounds
  have hp : 0 < Real.sqrt 2 * Real.pi := by linarith
  unfold lam
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

/-- `v̄² = 8 k_B T/(π m)`. -/
def vbar_sq : ℝ := 8 * kB * Tn / mN / Real.pi

theorem C_bounds : (648573 : ℝ) < 8 * kB * Tn / mN ∧ 8 * kB * Tn / mN < 648575 := by
  unfold kB Tn mN
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

theorem vbar_sq_bounds : (206447 : ℝ) < vbar_sq ∧ vbar_sq < 206448.2 := by
  obtain ⟨c1, c2⟩ := C_bounds
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  unfold vbar_sq
  constructor
  · rw [lt_div_iff₀ Real.pi_pos]; nlinarith
  · rw [div_lt_iff₀ Real.pi_pos]; nlinarith

theorem vbar_bounds : (454.3 : ℝ) < Real.sqrt vbar_sq ∧ Real.sqrt vbar_sq < 454.4 := by
  obtain ⟨a, b⟩ := vbar_sq_bounds
  constructor
  · exact Real.lt_sqrt_of_sq_lt (by nlinarith)
  · rw [Real.sqrt_lt' (by norm_num)]; nlinarith

theorem collision_frequency : (7.40e9 : ℝ) < Real.sqrt vbar_sq / lam ∧ Real.sqrt vbar_sq / lam < 7.45e9 := by
  obtain ⟨v1, v2⟩ := vbar_bounds
  obtain ⟨l1, l2⟩ := lam_bounds
  have hl : 0 < lam := by linarith
  constructor
  · rw [lt_div_iff₀ hl]; nlinarith
  · rw [div_lt_iff₀ hl]; nlinarith

/-! ## Viscosity -/

def sCE : ℝ := Real.sqrt (mN * kB * Tn / Real.pi)

theorem X_bounds : (1.75428e-46 : ℝ) < mN * kB * Tn ∧ mN * kB * Tn < 1.75429e-46 := by
  unfold mN kB Tn; constructor <;> norm_num

theorem sCE_bounds : (7.472e-24 : ℝ) < sCE ∧ sCE < 7.473e-24 := by
  obtain ⟨x1, x2⟩ := X_bounds
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  unfold sCE
  constructor
  · apply Real.lt_sqrt_of_sq_lt
    rw [lt_div_iff₀ Real.pi_pos]; nlinarith
  · rw [Real.sqrt_lt' (by norm_num), div_lt_iff₀ Real.pi_pos]; nlinarith

/-- First Chapman–Enskog approximation for hard spheres. -/
def etaCE : ℝ := 5 / (16 * dN ^ 2) * sCE

theorem etaCE_bounds : (1.7056e-5 : ℝ) < etaCE ∧ etaCE < 1.7059e-5 := by
  obtain ⟨s1, s2⟩ := sCE_bounds
  have c1 : (2.282688e18 : ℝ) < 5 / (16 * dN ^ 2) := by
    unfold dN; rw [lt_div_iff₀ (by norm_num)]; norm_num
  have c2 : 5 / (16 * dN ^ 2) < (2.282689e18 : ℝ) := by
    unfold dN; rw [div_lt_iff₀ (by norm_num)]; norm_num
  unfold etaCE
  constructor
  · have := mul_lt_mul'' c1 s1 (by norm_num) (by norm_num)
    linarith
  · have := mul_lt_mul'' c2 s2 (by linarith) (by linarith)
    linarith

/-- Viscosity of nitrogen at 0 °C, Pa s. -/
axiom eta_N2 : ℝ
/-- 16.6 μPa s with **our** bar ±0.2 μPa s. -/
axiom eta_N2_bar : (pm 16.6e-6 0.2e-6).mem eta_N2

theorem chapman_enskog_within_5_percent : |etaCE - eta_N2| < 0.05 * eta_N2 := by
  obtain ⟨a, b⟩ := etaCE_bounds
  obtain ⟨m1, m2⟩ := eta_N2_bar
  simp only [pm] at m1 m2
  rw [abs_lt]; constructor <;> linarith

theorem chapman_enskog_above_bar : (16.6e-6 + 0.2e-6 : ℝ) < etaCE := by
  obtain ⟨a, b⟩ := etaCE_bounds
  linarith

/-- Elementary mean-free-path estimate `η ≈ m v̄ / (3 √2 π d²)` (pressure-independent). -/
def etaElem : ℝ := mN / (3 * dN ^ 2) * (Real.sqrt vbar_sq / (Real.sqrt 2 * Real.pi))

theorem etaElem_upper : etaElem < 1.2e-5 := by
  obtain ⟨v1, v2⟩ := vbar_bounds
  obtain ⟨s1, s2⟩ := sqrt2pi_bounds
  have hp : 0 < Real.sqrt 2 * Real.pi := by linarith
  have hq : Real.sqrt vbar_sq / (Real.sqrt 2 * Real.pi) < 102.3 := by
    rw [div_lt_iff₀ hp]; nlinarith
  have hq0 : 0 ≤ Real.sqrt vbar_sq / (Real.sqrt 2 * Real.pi) := by positivity
  have hm : mN / (3 * dN ^ 2) < 1.1327e-7 := by
    unfold mN dN; rw [div_lt_iff₀ (by norm_num)]; norm_num
  have hm0 : 0 ≤ mN / (3 * dN ^ 2) := by unfold mN dN; positivity
  unfold etaElem
  have := mul_lt_mul'' hm hq hm0 hq0
  linarith

theorem elementary_excluded : etaElem < eta_N2 := by
  have a := etaElem_upper
  obtain ⟨m1, m2⟩ := eta_N2_bar
  simp only [pm] at m1
  linarith

end

end WikiPhysics.CollisionIntegral
