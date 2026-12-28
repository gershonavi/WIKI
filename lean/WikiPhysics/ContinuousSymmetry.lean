import Mathlib

/-!
# Continuous symmetry — סימטריה רציפה

* `rotation_preserves`: x² + y² is unchanged by a rotation (C² + S² = 1).
* `generator_sq`: J² = -1. `small_step`: a step (x - εy, y + εx) multiplies the length squared by 1 + ε².
* `four_steps`: four steps of size 1/4 take (1,0) to (161/256, 15/16).
* `round`, `square`, `round_quartic`: action of the generator -y ∂x + x ∂y on three polynomials
  (the partial derivatives are written out by hand).
* `det_rotation`, `det_reflection`, `flip_in_space`: 1, -1, and diag(1,-1,-1) has determinant 1
  and acts on the plane z = 0 as a reflection.
* `angular_momentum_conserved`: for a central force the derivative of m(x y' - y x') is 0;
  `anisotropic`: for the potential (x² + 2y²)/2 it is -xy.
* `aphelion_within_error_bar`: conservation between perihelion and aphelion gives 29.28 to 29.31 km/s,
  inside the bar of the tabulated value.
* `goldstone_flat`, `radial_stiff`: V = (x² + y² - 1)² vanishes on the circle, and V(1+e,0) = 4e² + 4e³ + e⁴.
* `dims`: 6 + 4 = 10 and 3² - 1 = 8.

Experimental axiom: aphelion speed of the Earth, 29.29 km/s (NASA Earth Fact Sheet); the bar
± 0.03 is ours. The distances 147.1, 152.1 and the speed 30.29 are inputs.
Not proved: Noether's theorem in general, Goldstone's theorem, the limit (1 + sX/n)^n.
* `commutator_xy`: [J_x, J_y] = J_z for the 3×3 generators; `shift_square`: the Taylor series of (x + s)²; `orbit_dims`; `crystal_momentum`.
* `energy_rate`: for L = m v²/2 − V the energy m v²/2 + V has zero derivative when m v' = −V'(x).
* The aphelion and perihelion data agree with NASA's Earth Fact Sheet (147.095, 152.100; 30.29, 29.29), looked up; the bar stays ours.
-/

namespace WikiPhysics.ContinuousSymmetry

noncomputable section

open Matrix

theorem rotation_preserves (C S x y : ℝ) (h : C ^ 2 + S ^ 2 = 1) :
    (C * x - S * y) ^ 2 + (S * x + C * y) ^ 2 = x ^ 2 + y ^ 2 := by
  linear_combination (x ^ 2 + y ^ 2) * h

def J : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]

theorem generator_sq : J * J = !![-1, 0; 0, -1] := by
  unfold J
  rw [Matrix.mul_fin_two]
  norm_num

theorem small_step (x y e : ℝ) :
    (x - e * y) ^ 2 + (y + e * x) ^ 2 = (1 + e ^ 2) * (x ^ 2 + y ^ 2) := by ring

def step (e : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1 - e * p.2, p.2 + e * p.1)

theorem two_steps : step (1 / 2) (step (1 / 2) (1, 0)) = (3 / 4, 1) := by
  unfold step; ext <;> norm_num

theorem four_steps : step (1 / 4) (step (1 / 4) (step (1 / 4) (step (1 / 4) (1, 0)))) =
    (161 / 256, 15 / 16) := by unfold step; ext <;> norm_num

theorem round (x y : ℝ) : -y * (2 * x) + x * (2 * y) = 0 := by ring

theorem square (x y : ℝ) : -y * (4 * x ^ 3) + x * (4 * y ^ 3) = 4 * x * y * (y ^ 2 - x ^ 2) := by
  ring

theorem square_not_symmetric : -(2 : ℝ) * (4 * 1 ^ 3) + 1 * (4 * 2 ^ 3) ≠ 0 := by norm_num

theorem round_quartic (x y : ℝ) :
    -y * (4 * x ^ 3 + 4 * x * y ^ 2) + x * (4 * x ^ 2 * y + 4 * y ^ 3) = 0 := by ring

theorem det_rotation (C S : ℝ) (h : C ^ 2 + S ^ 2 = 1) : (!![C, -S; S, C]).det = 1 := by
  rw [Matrix.det_fin_two_of]; linarith [h]

theorem det_reflection : (!![(1 : ℝ), 0; 0, -1]).det = -1 := by
  rw [Matrix.det_fin_two_of]; norm_num

def flip : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, -1, 0; 0, 0, -1]

theorem flip_in_space : flip.det = 1 := by
  unfold flip; simp [Matrix.det_fin_three]

theorem flip_on_plane (x y : ℝ) : flip.mulVec ![x, y, 0] = ![x, -y, 0] := by
  unfold flip
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- general rate of change of the angular momentum -/
theorem angular_momentum_rate (m ax ay t : ℝ) (x y vx vy : ℝ → ℝ)
    (hx : HasDerivAt x (vx t) t) (hy : HasDerivAt y (vy t) t)
    (hvx : HasDerivAt vx ax t) (hvy : HasDerivAt vy ay t) :
    HasDerivAt (fun s => m * (x s * vy s - y s * vx s)) (m * (x t * ay - y t * ax)) t := by
  have h := ((hx.mul hvy).sub (hy.mul hvx)).const_mul m
  convert h using 1
  ring

/-- central force: acceleration (k x, k y) with any factor k -/
theorem angular_momentum_conserved (m k t : ℝ) (x y vx vy : ℝ → ℝ)
    (hx : HasDerivAt x (vx t) t) (hy : HasDerivAt y (vy t) t)
    (hvx : HasDerivAt vx (k * x t) t) (hvy : HasDerivAt vy (k * y t) t) :
    HasDerivAt (fun s => m * (x s * vy s - y s * vx s)) 0 t := by
  have h := angular_momentum_rate m _ _ t x y vx vy hx hy hvx hvy
  have e : m * (x t * (k * y t) - y t * (k * x t)) = 0 := by ring
  rwa [e] at h

theorem anisotropic (x y : ℝ) : x * (-2 * y) - y * (-x) = -(x * y) := by ring

axiom vAph : ℝ
/-- speed of the Earth at aphelion in km/s; our bar -/
axiom vAph_bar : |vAph - 29.29| ≤ 0.03

theorem aphelion_within_error_bar : |147.1 * 30.29 / 152.1 - (29.29 : ℝ)| ≤ 0.03 := by
  rw [abs_le]; constructor <;> norm_num

theorem aphelion_vs_measured : |147.1 * 30.29 / 152.1 - vAph| ≤ 0.04 := by
  have b := abs_le.mp vAph_bar
  have l : (29.294 : ℝ) < 147.1 * 30.29 / 152.1 := by norm_num
  have u : (147.1 : ℝ) * 30.29 / 152.1 < 29.295 := by norm_num
  rw [abs_le]; constructor <;> linarith [b.1, b.2]

/-- if the speed did not change with distance, the value 30.29 would be outside the bar -/
theorem constant_speed_excluded : vAph ≠ 30.29 := by
  intro h
  have b := abs_le.mp vAph_bar
  rw [h] at b
  linarith [b.2]

def V (x y : ℝ) : ℝ := (x ^ 2 + y ^ 2 - 1) ^ 2

theorem goldstone_flat (C S : ℝ) (h : C ^ 2 + S ^ 2 = 1) : V C S = 0 := by
  unfold V; rw [h]; norm_num

theorem radial_stiff (e : ℝ) : V (1 + e) 0 = 4 * e ^ 2 + 4 * e ^ 3 + e ^ 4 := by unfold V; ring

theorem dims : 4 * 3 / 2 + 4 = 10 ∧ 3 ^ 2 - 1 = 8 := by constructor <;> norm_num

def Jx : Matrix (Fin 3) (Fin 3) ℤ := !![0, 0, 0; 0, 0, -1; 0, 1, 0]
def Jy : Matrix (Fin 3) (Fin 3) ℤ := !![0, 0, 1; 0, 0, 0; -1, 0, 0]
def Jz : Matrix (Fin 3) (Fin 3) ℤ := !![0, -1, 0; 1, 0, 0; 0, 0, 0]

theorem commutator_xy : Jx * Jy - Jy * Jx = Jz := by decide

theorem shift_square (x s : ℝ) : x ^ 2 + s * (2 * x) + s ^ 2 / 2 * 2 = (x + s) ^ 2 := by ring

theorem energy_rate (m t F : ℝ) (v U : ℝ → ℝ) (hv : HasDerivAt v (F / m) t) (hm : m ≠ 0)
    (hU : HasDerivAt U (-F * v t) t) : HasDerivAt (fun s => m * v s ^ 2 / 2 + U s) 0 t := by
  have h1 := (((hv.pow 2).const_mul m).div_const 2).add hU
  have k0 : m * (F / m) = F := by field_simp
  have key : m * (((2 : ℕ) : ℝ) * v t ^ (2 - 1) * (F / m)) / 2 + (-F * v t) = 0 := by
    have e : m * (((2 : ℕ) : ℝ) * v t ^ (2 - 1) * (F / m)) / 2 + (-F * v t) = (m * (F / m)) * v t - F * v t := by
      norm_num; ring
    rw [e, k0]; ring
  exact h1.congr_deriv key

theorem orbit_dims : 3 - 1 = 2 ∧ 4 - 1 = 3 := by norm_num

theorem crystal_momentum : |(6.626e-34 / 5e-10 : ℝ) - 1.325e-24| < 0.001e-24 ∧
    |(6.626e-34 / 5e-10 / 9.109e-31 : ℝ) - 1.455e6| < 0.001e6 := by
  constructor <;> (rw [abs_lt]; constructor <;> norm_num)

end

end WikiPhysics.ContinuousSymmetry
