import WikiPhysics.Basic

/-!
# Gauss's law for gravity (חוק גאוס לכבידה)

Checks of the derivations and worked numbers in the article.

Exact statements:
* `flux_of_sphere`: the flux of `GM/r²` through a sphere is `4πGM` for every radius;
* `cylinder`, `slab`: the enclosed mass gives `2Gλ/r` and `2πGσ`;
* `inside_ball`: `g = (4/3)πGρ r` inside a uniform ball; `cavity`: in an off-centre spherical cavity the field is uniform;
* `yukawa_flux`: with a Yukawa term the flux through a sphere depends on the radius (derivative computed), so `g` is
  divergence-free in vacuum only for `α = 0`;
* `gradients_vacuum`: the three gradients `2, -1, -1` add to zero.

Numbers: mean density of the Earth, slab of rock, gradients above ground and in a mine, mass inside the Sun's orbit.

Experiment (one axiom):
* `α` with `α_bar`: strength of a Yukawa correction at a range of 1.5 m from a Gauss-law test with a three-axis
  gradiometer, `(0.9 ± 4.6)·10⁻⁴` at two standard deviations (Moody and Paik 1993; the bar is **published**; the power of
  ten was missing in the extract that we read and is taken from memory, in agreement with the group's own "2 parts in 10⁴").
* `newton_within_error_bar`: `α = 0` is inside; `large_correction_outside_error_bar`: a correction of 0.1% is excluded.

Not checked here: the divergence theorem and the derivation from Newton's law for a general mass distribution.
-/

namespace WikiPhysics.GaussLawGravity

noncomputable section

open Real

theorem flux_of_sphere (G M r : ℝ) (hr : r ≠ 0) : G * M / r ^ 2 * (4 * π * r ^ 2) = 4 * π * G * M := by
  field_simp

theorem cylinder (G lam r L g : ℝ) (hr : r ≠ 0) (hL : L ≠ 0)
    (h : g * (2 * π * r * L) = 4 * π * G * (lam * L)) : g = 2 * G * lam / r := by
  have hpi := pi_ne_zero
  have h2 : (2 * π * L) * (g * r) = (2 * π * L) * (2 * G * lam) := by linear_combination h
  have h3 := mul_left_cancel₀ (by positivity : (2 * π * L) ≠ 0) h2
  rw [eq_div_iff hr]; exact h3

theorem slab (G σ A g : ℝ) (hA : A ≠ 0) (h : g * (2 * A) = 4 * π * G * (σ * A)) : g = 2 * π * G * σ := by
  have h2 : (2 * A) * g = (2 * A) * (2 * π * G * σ) := by linear_combination h
  exact mul_left_cancel₀ (by positivity : (2 * A) ≠ 0) h2

theorem inside_ball (G ρ r g : ℝ) (hr : r ≠ 0)
    (h : g * (4 * π * r ^ 2) = 4 * π * G * (ρ * (4 / 3 * π * r ^ 3))) : g = 4 / 3 * π * G * ρ * r := by
  have hpi := pi_ne_zero
  have h2 : (4 * π * r ^ 2) * g = (4 * π * r ^ 2) * (4 / 3 * π * G * ρ * r) := by linear_combination h
  exact mul_left_cancel₀ (by positivity : (4 * π * r ^ 2) ≠ 0) h2

/-- one component: full ball minus a ball centred at `d`. -/
theorem cavity (k x d : ℝ) : -k * x - -k * (x - d) = -k * d := by ring

/-- `r² g/(GM)` with a Yukawa term is `1 + α(1 + r/l)e^{-r/l}`; its derivative is `-α (r/l²) e^{-r/l}`. -/
theorem yukawa_flux (α l r : ℝ) (hl : l ≠ 0) :
    HasDerivAt (fun r => 1 + α * ((1 + r / l) * exp (-r / l))) (-α * (r / l ^ 2) * exp (-r / l)) r := by
  have h1 : HasDerivAt (fun r : ℝ => 1 + r / l) (1 / l) r := by
    simpa using ((hasDerivAt_id r).div_const l).const_add 1
  have h2 : HasDerivAt (fun r : ℝ => -r / l) (-1 / l) r := ((hasDerivAt_id r).neg).div_const l
  have h3 := ((h1.mul h2.exp).const_mul α).const_add 1
  convert h3 using 1
  generalize exp (-r / l) = u
  field_simp
  ring

theorem gradients_vacuum (G M r : ℝ) : 2 * (G * M / r ^ 3) + -(G * M / r ^ 3) + -(G * M / r ^ 3) = 0 := by ring

/-! ## Numbers -/

theorem earth_density : (5510 : ℝ) < 3 * 9.82 / (4 * π * 6.6743e-11 * 6.371e6) ∧
    3 * 9.82 / (4 * π * 6.6743e-11 * 6.371e6) < (5516 : ℝ) := by
  have h1 := pi_gt_d4; have h2 := pi_lt_d4
  have hp : 0 < 4 * π * 6.6743e-11 * 6.371e6 := by positivity
  constructor
  · rw [lt_div_iff₀ hp]; norm_num at h1 h2 ⊢; linarith
  · rw [div_lt_iff₀ hp]; norm_num at h1 h2 ⊢; linarith

/-- 1 km of rock, in mGal (1e-5 m/s²): about 112. -/
theorem bouguer : (111.9 : ℝ) < 2 * π * 6.6743e-11 * 2670 * 1000 * 1e5 ∧
    2 * π * 6.6743e-11 * 2670 * 1000 * 1e5 < (112.0 : ℝ) := by
  have h1 := pi_gt_d4; have h2 := pi_lt_d4
  constructor <;> norm_num <;> linarith

/-- gradient above ground `2g/R` = 0.308 mGal/m; in a mine it falls to 0.084. -/
theorem mine : (0.308 : ℝ) < 2 * 9.82 / 6.371e6 * 1e5 ∧ (2 * 9.82 / 6.371e6 * 1e5 : ℝ) < (0.309 : ℝ) ∧
    (0.084 : ℝ) < 2 * 9.82 / 6.371e6 * 1e5 - 4 * π * 6.6743e-11 * 2670 * 1e5 ∧
    2 * 9.82 / 6.371e6 * 1e5 - 4 * π * 6.6743e-11 * 2670 * 1e5 < (0.085 : ℝ) := by
  have h1 := pi_gt_d4; have h2 := pi_lt_d4
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩ <;> norm_num <;> linarith

/-- mass inside the Sun's orbit (220 km/s, 8 kpc): 9.0e10 solar masses. -/
theorem galaxy : (8.9e10 : ℝ) < 220000 ^ 2 * (8 * 3.0857e19) / 6.6743e-11 / 1.989e30 ∧
    (220000 ^ 2 * (8 * 3.0857e19) / 6.6743e-11 / 1.989e30 : ℝ) < (9.1e10 : ℝ) := by norm_num

/-! ## Experiment -/

axiom α : ℝ
axiom α_bar : (pm 0.9e-4 4.6e-4).mem α

theorem newton_within_error_bar : (pm 0.9e-4 4.6e-4).mem 0 := by
  constructor
  · show (0.9e-4 - 4.6e-4 : ℝ) ≤ 0; norm_num
  · show (0 : ℝ) ≤ 0.9e-4 + 4.6e-4; norm_num

theorem large_correction_outside_error_bar : |α| < 1e-3 := by
  have h1 : (0.9e-4 - 4.6e-4 : ℝ) ≤ α := α_bar.1
  have h2 : α ≤ (0.9e-4 + 4.6e-4 : ℝ) := α_bar.2
  rw [abs_lt]
  constructor <;> norm_num at h1 h2 ⊢ <;> linarith

end

end WikiPhysics.GaussLawGravity
