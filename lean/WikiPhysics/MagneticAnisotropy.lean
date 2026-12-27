import WikiPhysics.Basic

/-!
# Magnetic anisotropy (אנאיזוטרופיה מגנטית)

* **Shape anisotropy**: the demagnetising energy of a spheroid equals a constant plus
  `½ μ₀ M² (N⊥ − N∥) sin²θ`; numbers for an iron needle and an iron film.
* **Cubic anisotropy**: values 0, K₁/4 and K₁/3 + K₂/27 along [100], [110], [111]
  (written with the squares of the direction cosines).
* **Stoner–Wohlfarth**: the stationary value `1 + h²` at `cos θ = −h`, the barrier `(1 − h)²`,
  and that `1 + h²` bounds the energy from above for every angle.
* **Hard axis**: the energy is minimal at `sin θ = H/H_K`.
* Worked numbers: magnetoelastic term of nickel, exchange bias, anisotropy fields, blocking volume.

**Experimental axioms** (values from memory, bars **ours**, chosen to cover the spread of handbook
values): `K₁(Fe) = (4.8 ± 0.4)·10⁴ J/m³`, `M_s(Fe) = (1.71 ± 0.03)·10⁶ A/m`,
`K₁(Co) = (4.5 ± 0.5)·10⁵ J/m³`, `M_s(Co) = (1.42 ± 0.03)·10⁶ A/m`. From them:
`needle_shape_dominates` (the shape term of a long iron needle exceeds the crystalline one at least
15 times) and `co_field_within_error_bar` (the anisotropy field of cobalt is 0.63 ± 0.09 T).
Not checked: the domain-wall profile, the Néel–Arrhenius law, the molecular (NMR) section.
-/

namespace WikiPhysics.MagneticAnisotropy

open Real

noncomputable section

/-- shape anisotropy as a uniaxial term; `s = sin θ`, `k = cos θ` -/
theorem shape_uniaxial (μ M Np Nt s k : ℝ) (h1 : s ^ 2 + k ^ 2 = 1) :
    μ * M ^ 2 / 2 * (Np * k ^ 2 + Nt * s ^ 2) =
      μ * M ^ 2 / 2 * Np + μ * M ^ 2 / 2 * (Nt - Np) * s ^ 2 := by
  have : k ^ 2 = 1 - s ^ 2 := by linarith
  rw [this]; ring

theorem iron_needle : |(1.2566e-6 : ℝ) * (1.71e6) ^ 2 / 4 - 9.19e5| < 1e3 := by
  rw [abs_lt]; constructor <;> norm_num
theorem iron_film : |(1.2566e-6 : ℝ) * (1.71e6) ^ 2 / 2 - 1.84e6| < 3e3 := by
  rw [abs_lt]; constructor <;> norm_num

/-! ## Cubic anisotropy, arguments are squares of direction cosines -/

def Ecub (K1 K2 a b c : ℝ) : ℝ := K1 * (a * b + b * c + c * a) + K2 * (a * b * c)

theorem cub_100 (K1 K2 : ℝ) : Ecub K1 K2 1 0 0 = 0 := by unfold Ecub; ring
theorem cub_110 (K1 K2 : ℝ) : Ecub K1 K2 (1/2) (1/2) 0 = K1 / 4 := by unfold Ecub; ring
theorem cub_111 (K1 K2 : ℝ) : Ecub K1 K2 (1/3) (1/3) (1/3) = K1 / 3 + K2 / 27 := by
  unfold Ecub; ring

/-- for `K₁ > 0`, `K₂ = 0` the cube edges have minimal and the body diagonals maximal energy -/
theorem cub_bounds (K1 a b c : ℝ) (hK : 0 ≤ K1) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h1 : a + b + c = 1) : 0 ≤ Ecub K1 0 a b c ∧ Ecub K1 0 a b c ≤ K1 / 3 := by
  have h0 : 0 ≤ a * b + b * c + c * a := by positivity
  have h3 : a * b + b * c + c * a ≤ 1 / 3 := by
    have : (a + b + c) ^ 2 = 1 := by rw [h1]; norm_num
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
  unfold Ecub
  constructor
  · have := mul_nonneg hK h0; linarith
  · have := mul_le_mul_of_nonneg_left h3 hK; linarith

/-! ## Stoner–Wohlfarth, `x = cos θ` -/

def Esw (h x : ℝ) : ℝ := (1 - x ^ 2) - 2 * h * x

theorem sw_top (h : ℝ) : Esw h (-h) = 1 + h ^ 2 := by unfold Esw; ring
theorem sw_is_max (h x : ℝ) : Esw h x ≤ 1 + h ^ 2 := by
  unfold Esw; nlinarith [sq_nonneg (x + h)]
theorem sw_barrier (h : ℝ) : Esw h (-h) - Esw h (-1) = (1 - h) ^ 2 := by unfold Esw; ring
theorem sw_half : ((1 : ℝ) - 1 / 2) ^ 2 = 1 / 4 := by norm_num

/-- hard axis: `s = sin θ`, energy in units of K, `y = H/H_K` -/
theorem hard_axis (s y : ℝ) : y ^ 2 - 2 * y * y ≤ s ^ 2 - 2 * y * s := by
  nlinarith [sq_nonneg (s - y)]

/-! ## Measured inputs -/

axiom K_Fe : ℝ
axiom K_Fe_bar : (pm 4.8e4 0.4e4).mem K_Fe
axiom M_Fe : ℝ
axiom M_Fe_bar : (pm 1.71e6 0.03e6).mem M_Fe
axiom K_Co : ℝ
axiom K_Co_bar : (pm 4.5e5 0.5e5).mem K_Co
axiom M_Co : ℝ
axiom M_Co_bar : (pm 1.42e6 0.03e6).mem M_Co

theorem needle_shape_dominates : 15 * K_Fe < 1.2566e-6 * M_Fe ^ 2 / 4 := by
  obtain ⟨_, k2⟩ := K_Fe_bar
  obtain ⟨m1, _⟩ := M_Fe_bar
  norm_num at k2 m1
  have : (1680000 : ℝ) ^ 2 ≤ M_Fe ^ 2 := by
    apply pow_le_pow_left₀ (by norm_num) m1
  nlinarith

theorem co_field_within_error_bar : (pm 0.63 0.09).mem (2 * K_Co / M_Co) := by
  obtain ⟨k1, k2⟩ := K_Co_bar
  obtain ⟨m1, m2⟩ := M_Co_bar
  norm_num at k1 k2 m1 m2
  have hm : 0 < M_Co := by linarith
  constructor
  · show (0.63 : ℝ) - 0.09 ≤ _
    rw [le_div_iff₀ hm]; norm_num; linarith
  · show _ ≤ (0.63 : ℝ) + 0.09
    rw [div_le_iff₀ hm]; norm_num; linarith

/-! ## Other worked numbers -/

theorem nickel_stress : (3 / 2 : ℝ) * (-34e-6) * 1e8 = -5.1e3 := by norm_num
theorem exchange_bias : |(1e-4 : ℝ) / (1.42e6 * 5e-9) - 0.0141| < 1e-4 := by
  rw [abs_lt]; constructor <;> norm_num
theorem fe_field : |2 * (4.8e4 : ℝ) / 1.71e6 - 0.056| < 2e-3 := by
  rw [abs_lt]; constructor <;> norm_num
/-- blocking volume of cobalt at 300 K, m³ -/
theorem co_volume : |25.3 * (kB * 300) / 4.5e5 - 2.33e-25| < 1e-27 := by
  unfold kB; rw [abs_lt]; constructor <;> norm_num
/-- a 7.6 nm sphere has this volume to 2 % (π between 3.1415 and 3.1416) -/
theorem co_diameter : 2.29e-25 < π / 6 * (7.6e-9) ^ 3 ∧ π / 6 * (7.6e-9) ^ 3 < 2.31e-25 := by
  have h1 := Real.pi_gt_d4; have h2 := Real.pi_lt_d4
  constructor <;> norm_num at * <;> linarith

end

end WikiPhysics.MagneticAnisotropy
