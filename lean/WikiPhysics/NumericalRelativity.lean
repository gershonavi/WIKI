import WikiPhysics.Basic

/-!
# Numerical relativity (יחסות נומרית)

Checks of the derivations and worked numbers of the article (units `G = c = 1` where stated).

* **Brill–Lindquist data**: `f(r) = m/(2r)` has derivative `−m/(2r²)` (`HasDerivAt`), and the radial
  Laplacian `f'' + (2/r) f'` with `f'' = m/r³` vanishes; the far field of two punctures is
  `1 + (m₁ + m₂)/(2r)`; at the midpoint of two unit-mass punctures 4 apart, `ψ = 1.5`.
* **Single black hole**: `r ψ² = r + m + m²/(4r)`, its derivative `1 − m²/(4r²)` vanishes at
  `r = m/2`, where `ψ = 2` and the area `4π r² ψ⁴ = 16π m² = 4π (2m)²`.
* **Counting**: `(2·6 − 4 − 4)/2 = 2` physical degrees of freedom.
* **CFL**: for `C ≤ 1` and `0 ≤ s ≤ 1`, `2 − 4C²s ≥ −2` (stable); for `C = 1.05` the root
  `ξ = (−2.41 − √1.8081)/2` satisfies `ξ + 1/ξ = −2.41` and `ξ < −1.877`, and `1.877⁵⁰ > 10¹³`.
  The step counts `Δt = 0.5 · M/50 = M/100` and `2000 M / (M/100) = 2·10⁵`.
* **Convergence**: `Q = 2^p` for `p = 2` and `p = 4` (exact algebra); the worked
  `Q = 0.03/0.0075 = 4` and Richardson extrapolation `1.0025 − 0.0075/3 = 1`.
* **Energy**: `0.048 · 65 = 3.12` solar masses and `3.12 · 1.989·10³⁰ · (3·10⁸)²` lies between
  5.5·10⁴⁷ and 5.6·10⁴⁷ J; `36 + 29 − 62 = 3`.

**Experimental axiom**: the energy radiated in GW150914, `E_rad = 3.0 ± 0.5 M_⊙ c²`, as published by
LIGO/Virgo (2016; quoted from memory, the published interval is a 90 % credible interval). The
"theory" value is the radiated fraction 4.8 % of the total mass for an equal-mass non-spinning merger,
a number taken from the numerical-relativity literature (quoted, **not** computed here), times the
total mass 65 `M_⊙`. The theorem `Erad_within_error_bar` proves that `0.048 · 65` lies inside the bar.
This is only a consistency check: GW150914 was not exactly equal-mass, and the fraction itself is
an output of simulations that cannot be reproduced in Lean.
Not checked: the evolution equations, BSSN or harmonic formulations, and the leapfrog error itself.
-/

namespace WikiPhysics.NumericalRelativity

open Real

noncomputable section

/-! ## Brill–Lindquist -/

theorem bl_deriv (m r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (fun s => m / (2 * s)) (-m / (2 * r ^ 2)) r := by
  have h := ((hasDerivAt_id' r).const_mul 2).inv (by simpa using hr)
  have h2 := h.const_mul m
  convert h2 using 1 <;> first | (funext s; simp [div_eq_mul_inv]) | (field_simp; ring) | field_simp | ring

theorem bl_laplace (m r : ℝ) (hr : r ≠ 0) : m / r ^ 3 + (2 / r) * (-m / (2 * r ^ 2)) = 0 := by
  first | (field_simp; ring) | field_simp

theorem bl_far_field (m1 m2 r : ℝ) : 1 + m1 / (2 * r) + m2 / (2 * r) = 1 + (m1 + m2) / (2 * r) := by
  ring

theorem bl_midpoint : (1 : ℝ) + 1 / (2 * 2) + 1 / (2 * 2) = 1.5 := by norm_num

/-! ## Single black hole: minimal surface -/

theorem r_psi_sq (m r : ℝ) (hr : r ≠ 0) : r * (1 + m / (2 * r)) ^ 2 = r + m + m ^ 2 / (4 * r) := by
  first | (field_simp; ring) | field_simp

theorem throat (m : ℝ) (hm : m ≠ 0) : 1 - m ^ 2 / (4 * (m / 2) ^ 2) = 0 := by
  first | (field_simp; ring) | field_simp

theorem psi_throat (m : ℝ) (hm : m ≠ 0) : 1 + m / (2 * (m / 2)) = 2 := by
  first | (field_simp; ring) | field_simp | (rw [show 2 * (m / 2) = m by ring, div_self hm]; norm_num)

theorem area_throat (m : ℝ) : 4 * π * (m / 2) ^ 2 * 2 ^ 4 = 16 * π * m ^ 2 ∧
    16 * π * m ^ 2 = 4 * π * (2 * m) ^ 2 := by
  constructor <;> ring

/-! ## Degrees of freedom -/

theorem dof : ((2 * 6 - 4 - 4) / 2 : ℕ) = 2 := by norm_num

/-! ## CFL condition -/

theorem cfl_stable (C s : ℝ) (hC0 : 0 ≤ C) (hC : C ≤ 1) (hs0 : 0 ≤ s) (hs : s ≤ 1) :
    -2 ≤ 2 - 4 * C ^ 2 * s := by
  have h1 : C ^ 2 ≤ 1 := by nlinarith
  have h2 : C ^ 2 * s ≤ 1 := by nlinarith [sq_nonneg C]
  linarith

theorem cfl_rhs : (2 : ℝ) - 4 * 1.05 ^ 2 * 1 = -2.41 := by norm_num

def xi : ℝ := (-2.41 - Real.sqrt 1.8081) / 2

theorem sqrt_disc : Real.sqrt 1.8081 = Real.sqrt (2.41 ^ 2 - 4) := by norm_num

theorem xi_root : xi + 1 / xi = -2.41 := by
  have hs : Real.sqrt 1.8081 ^ 2 = 1.8081 := Real.sq_sqrt (by norm_num)
  have hpos : 0 ≤ Real.sqrt 1.8081 := Real.sqrt_nonneg _
  have hneg : xi < 0 := by unfold xi; linarith
  have hne : xi ≠ 0 := hneg.ne
  field_simp
  unfold xi
  nlinarith [hs, hpos]

theorem sqrt_1_8081 : (1.3446 : ℝ) < Real.sqrt 1.8081 := by
  rw [show (1.3446 : ℝ) = Real.sqrt (1.3446 ^ 2) by rw [Real.sqrt_sq]; norm_num]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

theorem xi_unstable : xi < -1.877 := by
  have := sqrt_1_8081; unfold xi; linarith

theorem growth_50 : (10 : ℝ) ^ 13 < 1.877 ^ 50 := by norm_num

theorem time_step (M : ℝ) : 0.5 * (M / 50) = M / 100 := by ring

theorem step_count (M : ℝ) (hM : M ≠ 0) : 2000 * M / (M / 100) = 200000 := by
  rw [div_eq_iff (div_ne_zero hM (by norm_num))]; ring

/-! ## Convergence factor -/

theorem conv_factor_p2 (C h : ℝ) (hC : C ≠ 0) (hh : h ≠ 0) :
    (C * h ^ 2 - C * (h / 2) ^ 2) / (C * (h / 2) ^ 2 - C * (h / 4) ^ 2) = 2 ^ 2 := by
  have : C * (h / 2) ^ 2 - C * (h / 4) ^ 2 = C * h ^ 2 * (3 / 16) := by ring
  rw [this]
  have hne : C * h ^ 2 * (3 / 16) ≠ 0 := mul_ne_zero (mul_ne_zero hC (pow_ne_zero _ hh)) (by norm_num)
  rw [div_eq_iff hne]; ring

theorem conv_factor_p4 (C h : ℝ) (hC : C ≠ 0) (hh : h ≠ 0) :
    (C * h ^ 4 - C * (h / 2) ^ 4) / (C * (h / 2) ^ 4 - C * (h / 4) ^ 4) = 2 ^ 4 := by
  have : C * (h / 2) ^ 4 - C * (h / 4) ^ 4 = C * h ^ 4 * (15 / 256) := by ring
  rw [this]
  have hne : C * h ^ 4 * (15 / 256) ≠ 0 := mul_ne_zero (mul_ne_zero hC (pow_ne_zero _ hh)) (by norm_num)
  rw [div_eq_iff hne]; ring

theorem worked_Q : ((1.0400 : ℝ) - 1.0100) / (1.0100 - 1.0025) = 4 := by norm_num

theorem richardson : (1.0025 : ℝ) + (1.0025 - 1.0100) / (2 ^ 2 - 1) = 1 := by norm_num

/-! ## Radiated energy -/

theorem radiated_mass : (0.048 : ℝ) * 65 = 3.12 := by norm_num

theorem radiated_energy : 5.5e47 < (3.12 : ℝ) * 1.989e30 * (3e8) ^ 2 ∧
    (3.12 : ℝ) * 1.989e30 * (3e8) ^ 2 < 5.6e47 := by
  constructor <;> norm_num

theorem mass_deficit : (36 : ℝ) + 29 - 62 = 3 := by norm_num

/-- energy radiated in GW150914, in solar masses -/
axiom Erad_exp : ℝ
/-- published: 3.0 ± 0.5 solar masses (90 % credible interval) -/
axiom Erad_exp_bar : 2.5 ≤ Erad_exp ∧ Erad_exp ≤ 3.5

theorem Erad_within_error_bar : |(0.048 : ℝ) * 65 - 3.0| ≤ 0.5 := by
  rw [abs_le]; constructor <;> norm_num

theorem Erad_theory_vs_exp : |(0.048 : ℝ) * 65 - Erad_exp| ≤ 1 := by
  obtain ⟨h1, h2⟩ := Erad_exp_bar
  rw [abs_le]; constructor <;> linarith

end

end WikiPhysics.NumericalRelativity
