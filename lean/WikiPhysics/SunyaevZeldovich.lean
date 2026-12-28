import WikiPhysics.Basic

/-!
# Sunyaev–Zeldovich effect (אפקט סוניאייב–זלדוביץ')

Checks of the derivations and worked numbers in the article.

Exact statements:
* `kompaneets_low`: for `n = 1/x` the diffusion operator `x⁻²(x⁴ n')'` gives `-2n`: a temperature decrement `-2y`;
* `null_between`: the function `x(eˣ+1) - 4(eˣ-1)` changes sign between `x = 3.82` and `x = 3.84`;
  `null_frequency`: these correspond to 216.9 and 218.1 GHz at 2.7255 K;
* `redshift_free`: `hν(1+z)/(kT(1+z)) = hν/(kT)`;
* `hubble`: the ratio `y²/S` depends on the distance as `D_A`, not on the density.

Experiment (two axioms):
* `β` with `β_bar`: exponent in `T(z) = T₀(1+z)^{1-β}` from the SZ effect of Planck clusters, `0.009 ± 0.017`
  (Hurier et al. 2014, arXiv:1311.4694; the bar is **published**, one standard deviation).
* `adiabatic_within_error_bar`: `β = 0`, the prediction of an expanding universe, is inside;
  `constant_temperature_outside_error_bar`: `β = 1`, a background that never cooled, is excluded.
* `vB` with `vB_bar`: kinetic-SZ velocity `3450 ± 900 km/s` of a subcluster of MACS J0717.5+3745 (Sayers et al. 2013,
  arXiv:1312.3680; **published** bar); `optical_velocity_within_error_bar`: the independent optical value 3238 km/s is inside.

Not checked here: the Kompaneets equation itself, the full spectral function, cluster numbers taken as typical values.
-/

namespace WikiPhysics.SunyaevZeldovich

noncomputable section

open Real

theorem kompaneets_low (x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun x : ℝ => x⁻¹) (-(x ^ 2)⁻¹) x ∧ x ^ 4 * -(x ^ 2)⁻¹ = -x ^ 2 ∧
    HasDerivAt (fun x : ℝ => -x ^ 2) (-(2 * x)) x ∧ (x ^ 2)⁻¹ * -(2 * x) = -2 * x⁻¹ := by
  refine ⟨hasDerivAt_inv hx, ?_, ?_, ?_⟩
  · field_simp
  · have h := (hasDerivAt_pow 2 x).neg
    convert h using 1
    norm_num
  · field_simp

/-- sign of `x coth(x/2) - 4`, multiplied by `eˣ - 1`. -/
def nullF (x : ℝ) : ℝ := x * (exp x + 1) - 4 * (exp x - 1)

theorem exp_low : (43.5 : ℝ) < exp 3.82 := by
  have e1 := exp_one_gt_d9
  have a : (43.5 : ℝ) ^ 50 < exp 1 ^ 191 :=
    lt_trans (by norm_num) (pow_lt_pow_left₀ e1 (by norm_num) (by norm_num))
  have b : exp 1 ^ 191 = exp 3.82 ^ 50 := by
    rw [← exp_nat_mul, ← exp_nat_mul]; norm_num
  rw [b] at a
  exact lt_of_pow_lt_pow_left₀ 50 (exp_pos _).le a

theorem exp_high : exp 3.84 < (48.9 : ℝ) := by
  have e2 := exp_one_lt_d9
  have a : exp 1 ^ 96 < (48.9 : ℝ) ^ 25 :=
    lt_trans (pow_lt_pow_left₀ e2 (exp_pos 1).le (by norm_num)) (by norm_num)
  have b : exp 1 ^ 96 = exp 3.84 ^ 25 := by
    rw [← exp_nat_mul, ← exp_nat_mul]; norm_num
  rw [b] at a
  exact lt_of_pow_lt_pow_left₀ 25 (by norm_num) a

theorem null_between : nullF 3.82 < 0 ∧ 0 < nullF 3.84 := by
  have h1 := exp_low; have h2 := exp_high
  unfold nullF
  constructor <;> linarith

theorem null_frequency : (216.9e9 : ℝ) < 3.82 * (kB * 2.7255 / h) ∧ 3.84 * (kB * 2.7255 / h) < (218.1e9 : ℝ) := by
  unfold kB h; norm_num

theorem redshift_free (hν kT z : ℝ) (h1 : 1 + z ≠ 0) (h2 : kT ≠ 0) :
    hν * (1 + z) / (kT * (1 + z)) = hν / kT := by field_simp

/-- `y = a n θ D`, `S = b n² θ D`: then `y²/S = (a²/b) θ² D · ...` is independent of the density `n`. -/
theorem hubble (a b n s D : ℝ) (hb : b ≠ 0) (hn : n ≠ 0) (hD : D ≠ 0) :
    (a * n * s * D) ^ 2 / (b * n ^ 2 * D) = a ^ 2 / b * s ^ 2 * D := by field_simp

/-! ## Worked numbers -/

/-- `kT = 8 keV`, optical depth 0.005: `y = 7.8e-5`, decrement `2 y T = 0.43 mK`. -/
theorem worked_cluster : (0.0156 : ℝ) < 8 / 511 ∧ (8 / 511 : ℝ) < (0.0157 : ℝ) ∧
    (7.8e-5 : ℝ) < 0.005 * (8 / 511) ∧ (0.005 * (8 / 511) : ℝ) < (7.9e-5 : ℝ) ∧
    (425 : ℝ) < 2 * (0.005 * (8 / 511)) * 2.7255e6 ∧ (2 * (0.005 * (8 / 511)) * 2.7255e6 : ℝ) < (428 : ℝ) := by norm_num

/-- optical depth: density 3000 per m³ over 0.8 Mpc. -/
theorem worked_depth : (0.0049 : ℝ) < 6.6524e-29 * 3000 * (0.8 * 3.0857e22) ∧
    (6.6524e-29 * 3000 * (0.8 * 3.0857e22) : ℝ) < (0.0050 : ℝ) := by norm_num

/-- kinetic effect at 1000 km/s: 45 µK. -/
theorem worked_kinetic : (45 : ℝ) < 0.005 * (1e6 / c) * 2.7255e6 ∧ 0.005 * (1e6 / c) * 2.7255e6 < (46 : ℝ) := by
  unfold c; norm_num

/-! ## Experiment -/

axiom β : ℝ
axiom β_bar : (pm 0.009 0.017).mem β

theorem adiabatic_within_error_bar : (pm 0.009 0.017).mem 0 := by
  constructor
  · show (0.009 - 0.017 : ℝ) ≤ 0; norm_num
  · show (0 : ℝ) ≤ 0.009 + 0.017; norm_num

theorem constant_temperature_outside_error_bar : β < 1 := by
  have h : β ≤ (0.009 + 0.017 : ℝ) := β_bar.2
  linarith

/-- line-of-sight velocity (km/s) of subcluster B of MACS J0717.5+3745 from the kinetic effect. -/
axiom vB : ℝ
axiom vB_bar : (pm 3450 900).mem vB

theorem optical_velocity_within_error_bar : (pm 3450 900).mem 3238 := by
  constructor
  · show (3450 - 900 : ℝ) ≤ 3238; norm_num
  · show (3238 : ℝ) ≤ 3450 + 900; norm_num

theorem at_rest_outside_error_bar : 0 < vB := by
  have h : (3450 - 900 : ℝ) ≤ vB := vB_bar.1
  linarith

end

end WikiPhysics.SunyaevZeldovich
