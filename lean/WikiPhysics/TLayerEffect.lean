import Mathlib

/-!
# T-layer effect (self-sustained hot conducting layer in MHD flow)

Model statements used in the article (no experimental axiom: the article's
numbers are illustrative model estimates).

* Thermal (Joule) runaway: if Joule heating scales as `A T^p` and losses as
  `C T^q` with `p > q`, then at any equilibrium the heating slope exceeds the
  loss slope, so the equilibrium is unstable.
* Spitzer heating (`p = 3/2`) against bremsstrahlung (`q = 1/2`): the equilibrium
  is `T* = C / A`.
* Current sharing between two parallel layers in the same electric field:
  a 10 % hotter layer carries `1.1^{3/2} ∈ (1.15, 1.16)` times more current.
* Pressure balance `B^2 / (2 μ0) = ρ u^2` for ρ = 0.01 kg/m³, u = 10 km/s,
  with μ0 = 4π·10⁻⁷: B ∈ (1.585, 1.586) T.
-/

namespace WikiPhysics.TLayerEffect

open Real

/-- Heating slope minus loss slope for power laws `A T^p`, `C T^q`. -/
noncomputable def slopeDiff (A C p q T : ℝ) : ℝ :=
  A * (p * T ^ (p - 1)) - C * (q * T ^ (q - 1))

theorem heating_hasDerivAt (A p T : ℝ) (hT : 0 < T) :
    HasDerivAt (fun x => A * x ^ p) (A * (p * T ^ (p - 1))) T :=
  (Real.hasDerivAt_rpow_const (Or.inl hT.ne')).const_mul A

/-- At an equilibrium `A T^p = C T^q` with `p > q`, heating grows faster than losses. -/
theorem runaway (A C p q T : ℝ) (hT : 0 < T) (hA : 0 < A) (hpq : q < p)
    (heq : A * T ^ p = C * T ^ q) : 0 < slopeDiff A C p q T := by
  unfold slopeDiff
  rw [Real.rpow_sub_one hT.ne', Real.rpow_sub_one hT.ne']
  have h1 : A * (p * (T ^ p / T)) - C * (q * (T ^ q / T))
      = (p * (A * T ^ p) - q * (C * T ^ q)) / T := by
    field_simp
    try ring
  rw [h1, ← heq]
  have hX : 0 < A * T ^ p := mul_pos hA (Real.rpow_pos_of_pos hT p)
  apply div_pos _ hT
  nlinarith

/-- Spitzer heating `A T^{3/2}` balances bremsstrahlung `C T^{1/2}` at `T = C/A`. -/
theorem spitzer_equilibrium (A C : ℝ) (hA : 0 < A) (hC : 0 < C) :
    A * (C / A) ^ ((3:ℝ)/2) = C * (C / A) ^ ((1:ℝ)/2) := by
  have hT : 0 < C / A := div_pos hC hA
  have : (C / A) ^ ((3:ℝ)/2) = (C / A) * (C / A) ^ ((1:ℝ)/2) := by
    rw [show ((3:ℝ)/2) = 1 + 1/2 by norm_num, Real.rpow_add hT, Real.rpow_one]
  rw [this]
  field_simp

/-- A 10 % hotter parallel layer (σ ∝ T^{3/2}) carries 1.1·√1.1 ∈ (1.15, 1.16) times
more current in the same electric field. -/
theorem current_ratio : 1.15 < (1.1:ℝ) * Real.sqrt 1.1 ∧ (1.1:ℝ) * Real.sqrt 1.1 < 1.16 := by
  have h1 : (1.0488:ℝ) < Real.sqrt 1.1 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : Real.sqrt 1.1 < (1.0489:ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> nlinarith

/-- `1.1 · √1.1 = 1.1^{3/2}`. -/
theorem current_ratio_rpow : (1.1:ℝ) ^ ((3:ℝ)/2) = 1.1 * Real.sqrt 1.1 := by
  rw [show ((3:ℝ)/2) = 1 + 1/2 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one,
    Real.sqrt_eq_rpow]

/-- Magnetic field needed to stop a flow with ρu² = 10⁶ Pa: B = √(2 μ0 ρ u²) = √(0.8π). -/
theorem pressure_balance_field :
    (1.585:ℝ) < Real.sqrt (2 * (4 * π * 1e-7) * (0.01 * (1e4) ^ 2)) ∧
    Real.sqrt (2 * (4 * π * 1e-7) * (0.01 * (1e4) ^ 2)) < 1.586 := by
  have hx : 2 * (4 * π * 1e-7) * (0.01 * ((1e4:ℝ)) ^ 2) = 0.8 * π := by ring
  rw [hx]
  have hp1 := Real.pi_gt_d6
  have hp2 := Real.pi_lt_d6
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; nlinarith
  · rw [Real.sqrt_lt' (by norm_num)]; nlinarith

end WikiPhysics.TLayerEffect
