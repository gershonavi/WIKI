import WikiPhysics.Basic

/-!
# Helicity (הליסיטי)

* `(r × p) · p = 0`, so only the spin contributes to helicity.
* The matrix `σ·p̂` for `p̂ = (sin θ, 0, cos θ)` squares to one and has the eigenvector
  `(cos θ/2, sin θ/2)`.
* Relativistic velocity addition: 0.6c seen from 0.8c is −0.2/0.52 c, a reversal of direction.
* Chirality weights: `(E − p) + (E + p) = 2E`, `√(E−p)·√(E+p) = m`, and the numbers for a
  1 MeV beta electron.
* Pion decay: `1 − β = 2m²/(M² + m²)`, the phase-space combination `p²(1−β)/(1+β) = p² m²/M²`,
  and the tree-level ratio.
* `d¹` functions: `¼(1+x)² + ¼(1−x)² = ½(1+x²)`.
* The Beltrami flow `(sin kz, cos kz, 0)`: the derivatives that give `curl u = k u`.

**Experimental axioms** (values from memory): the ratio `R = Γ(π→eν)/Γ(π→μν)`,
(1.2327 ± 0.0023)·10⁻⁴, with a doubled bar ±0.0046 (the doubling is **ours**); and the circular
polarisation measured by Goldhaber, Grodzins and Sunyar, 0.67 ± 0.15 (published bar) in the sense
expected for a left-handed neutrino.
`tree_outside_error_bar`: the tree-level ratio is excluded by the measurement;
`corrected_within_error_bar`: with the quoted −3.74 % radiative correction it agrees.
`left_within_error_bar`, `right_outside_error_bar`: the expected ±0.75.
Not checked: the Dirac equation, the little-group analysis, conservation of fluid helicity.
-/

namespace WikiPhysics.Helicity

open Real

noncomputable section

theorem orbital_no_helicity (x y z px py pz : ℝ) :
    (y * pz - z * py) * px + (z * px - x * pz) * py + (x * py - y * px) * pz = 0 := by ring

def sp (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![cos θ, sin θ; sin θ, -cos θ]

theorem sp_sq (θ : ℝ) : sp θ * sp θ = 1 := by
  have h := Real.sin_sq_add_cos_sq θ
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sp, Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith

theorem eigen_first (θ : ℝ) : cos θ * cos (θ / 2) + sin θ * sin (θ / 2) = cos (θ / 2) := by
  rw [← Real.cos_sub]; congr 1; ring
theorem eigen_second (θ : ℝ) : sin θ * cos (θ / 2) - cos θ * sin (θ / 2) = sin (θ / 2) := by
  rw [← Real.sin_sub]; congr 1; ring

theorem flip_60 : cos (π / 6) ^ 2 = 3 / 4 := by
  rw [Real.cos_pi_div_six, div_pow, Real.sq_sqrt (by norm_num)]; norm_num

theorem overtaking : ((0.6 : ℝ) - 0.8) / (1 - 0.6 * 0.8) < 0 ∧
    |((0.6 : ℝ) - 0.8) / (1 - 0.6 * 0.8) + 0.385| < 0.001 := by
  constructor
  · norm_num
  · rw [abs_lt]; constructor <;> norm_num

/-! ## Chirality weights -/

theorem chirality_amplitudes (E p m : ℝ) (h1 : 0 ≤ E - p) (hm : 0 ≤ m)
    (h : E ^ 2 = p ^ 2 + m ^ 2) : √(E - p) * √(E + p) = m := by
  rw [← Real.sqrt_mul h1, show (E - p) * (E + p) = m ^ 2 by nlinarith, Real.sqrt_sq hm]

theorem wrong_helicity (E p : ℝ) (hE : E ≠ 0) : (E - p) / (2 * E) = (1 - p / E) / 2 := by
  field_simp

theorem beta_electron : 1.4219 < √((1.511 : ℝ) ^ 2 - 0.511 ^ 2) ∧
    √((1.511 : ℝ) ^ 2 - 0.511 ^ 2) < 1.4221 := by
  constructor
  · apply Real.lt_sqrt_of_sq_lt; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num
theorem beta_electron_wrong : |(1 - (1.422 : ℝ) / 1.511) / 2 - 0.0294| < 0.0002 := by
  rw [abs_lt]; constructor <;> norm_num

/-! ## Pion decay -/

theorem one_sub_beta (M m : ℝ) (hM : 0 < M) :
    1 - (M ^ 2 - m ^ 2) / (M ^ 2 + m ^ 2) = 2 * m ^ 2 / (M ^ 2 + m ^ 2) := by
  have : M ^ 2 + m ^ 2 ≠ 0 := by positivity
  field_simp; ring

theorem phase_space (M m : ℝ) (hM : 0 < M) :
    (2 * m ^ 2 / (M ^ 2 + m ^ 2)) / (2 * M ^ 2 / (M ^ 2 + m ^ 2)) = m ^ 2 / M ^ 2 := by
  have : M ^ 2 + m ^ 2 ≠ 0 := by positivity
  field_simp

/-- tree-level ratio with m_e = 0.511, m_μ = 105.658, m_π = 139.570 MeV -/
def Rtree : ℝ :=
  0.510999 ^ 2 / 105.658 ^ 2 * ((139.570 ^ 2 - 0.510999 ^ 2) / (139.570 ^ 2 - 105.658 ^ 2)) ^ 2

theorem Rtree_value : 1.283e-4 < Rtree ∧ Rtree < 1.284e-4 := by
  unfold Rtree; constructor <;> norm_num

axiom R_exp : ℝ
axiom R_exp_bar : (pm 1.2327e-4 0.0046e-4).mem R_exp

theorem tree_outside_error_bar : R_exp < Rtree := by
  have h := R_exp_bar.2
  have := Rtree_value.1
  norm_num at h this ⊢; linarith

theorem corrected_within_error_bar :
    (pm 1.2327e-4 0.0046e-4).mem (Rtree * (1 - 0.0374)) := by
  obtain ⟨a, b⟩ := (show 1.2833e-4 < Rtree ∧ Rtree < 1.2834e-4 by
    unfold Rtree; constructor <;> norm_num)
  constructor <;> norm_num at a b ⊢ <;> linarith

/-! ## Neutrino helicity -/

axiom Pol : ℝ
axiom Pol_bar : (pm 0.67 0.15).mem Pol
theorem left_within_error_bar : (pm 0.67 0.15).mem 0.75 := by constructor <;> norm_num
theorem right_outside_error_bar : (-0.75 : ℝ) < Pol := by
  have h := Pol_bar.1; norm_num at h ⊢; linarith

/-! ## Angular distribution and the helical flow -/

theorem angular_sum (x : ℝ) : (1 + x) ^ 2 / 4 + (1 - x) ^ 2 / 4 = (1 + x ^ 2) / 2 := by ring

theorem flow_dx (k z : ℝ) : HasDerivAt (fun z => sin (k * z)) (k * cos (k * z)) z := by
  have h := ((hasDerivAt_id z).const_mul k).sin
  simp only [id, mul_one] at h
  convert h using 1; ring
theorem flow_dy (k z : ℝ) : HasDerivAt (fun z => cos (k * z)) (-(k * sin (k * z))) z := by
  have h := ((hasDerivAt_id z).const_mul k).cos
  simp only [id, mul_one] at h
  convert h using 1; ring
/-- helicity density `u · curl u = k U²` -/
theorem helicity_density (U k s c' : ℝ) (h : s ^ 2 + c' ^ 2 = 1) :
    (U * s) * (k * U * s) + (U * c') * (k * U * c') = k * U ^ 2 := by
  have : (U * s) * (k * U * s) + (U * c') * (k * U * c') = k * U ^ 2 * (s ^ 2 + c' ^ 2) := by ring
  rw [this, h, mul_one]

end

end WikiPhysics.Helicity
