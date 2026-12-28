import WikiPhysics.Basic

/-!
# Skyrmion (סקירמיון)

Exact statements:
* `octants`: eight octants of the unit sphere cover 4π, so the nine-spin example has |Q| = 1;
* `charge_from_ends`: `-cos θ` is an antiderivative of `sin θ · θ'`, and the end values give Q = -m;
* `stable_size`: `E₀ - a s + b s²` has its minimum at `a/(2b)`;
* `skyrme_virial`: at the stationary size of `E₂ s + E₄/s` the two parts are equal;
* `spiral`: `A q² - D q` is smallest at `q = D/(2A)`;
* `rotor`: the nucleon-delta rotor numbers.

Experiment (axioms):
* `rhoTop`: topological Hall resistivity of MnSi, 4 ± 1 nΩ cm (as quoted by Ritz et al. from Neubauer et al. 2009).
  `simple_formula_outside_error_bar`: P R₀ B = 22 nΩ cm (P = 0.1, R₀ = 1.7e-10, B = 13.15 T) is excluded. The inputs P and R₀
  are rough, so the theorem says only that this simple product with these inputs fails.
* `mu_p`: proton magnetic moment, 2.79284734463(82) nuclear magnetons (CODATA 2018 value, from memory; the bar here, 1e-6, is OURS and wider).
  `skyrme_model_outside_error_bar`: the 1.87 of Adkins, Nappi and Witten is excluded, by about a third.

Not checked: the relation of Q to the solid angle in general, the Berry phase, the numerical solution of the Skyrme model.
-/

namespace WikiPhysics.SkyrmionTopology

noncomputable section

open Real

theorem octants : 8 * (4 * π / 8) / (4 * π) = 1 := by
  have h : (4 * π) ≠ 0 := by positivity
  field_simp

theorem charge_from_ends (f : ℝ → ℝ) (f' x : ℝ) (h : HasDerivAt f f' x) :
    HasDerivAt (fun x => -cos (f x)) (sin (f x) * f') x := by
  convert h.cos.neg using 1; ring

theorem end_values (m : ℝ) : m / 2 * (cos π - cos 0) = -m := by
  rw [cos_pi, cos_zero]; ring

theorem stable_size (E₀ a b s : ℝ) (hb : 0 < b) :
    E₀ - a * (a / (2 * b)) + b * (a / (2 * b)) ^ 2 ≤ E₀ - a * s + b * s ^ 2 := by
  have h : E₀ - a * s + b * s ^ 2 - (E₀ - a * (a / (2 * b)) + b * (a / (2 * b)) ^ 2) = b * (s - a / (2 * b)) ^ 2 := by
    field_simp
    ring
  have h2 : 0 ≤ b * (s - a / (2 * b)) ^ 2 := by positivity
  linarith

theorem skyrme_virial (E₂ E₄ s : ℝ) (hs : s ≠ 0) (h : E₂ - E₄ / s ^ 2 = 0) : E₂ * s = E₄ / s := by
  have h1 : E₂ = E₄ / s ^ 2 := by linarith
  rw [h1]
  field_simp

theorem spiral (A D q : ℝ) (hA : 0 < A) : A * (D / (2 * A)) ^ 2 - D * (D / (2 * A)) ≤ A * q ^ 2 - D * q := by
  have h := stable_size 0 D A q hA
  linarith

/-- 4πA/D for A = 2.0 pJ/m and D = 3.9 mJ/m², in nm -/
theorem spiral_period : (6.4 : ℝ) < 4 * π * 2.0 / 3.9 ∧ 4 * π * 2.0 / 3.9 < (6.5 : ℝ) := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith

/-- one flux quantum h/e in the area 2λ²/√3, λ = 16.5 nm: B² = 3 (h/e)²/(4 λ⁴) -/
theorem emergent_field :
    (13.1 : ℝ) ^ 2 < 3 * (h / e) ^ 2 / (4 * 16.5e-9 ^ 4) ∧ 3 * (h / e) ^ 2 / (4 * 16.5e-9 ^ 4) < (13.2 : ℝ) ^ 2 := by
  unfold h e
  constructor <;> norm_num

/-! ## Topological Hall effect -/

/-- nΩ cm (1 nΩ cm = 1e-11 Ω m) -/
axiom rhoTop : ℝ
axiom rhoTop_bar : (pm 4 1).mem rhoTop

def simpleHall : ℝ := 0.1 * 1.7e-10 * 13.15 / 1e-11

theorem simple_value : (22.3 : ℝ) < simpleHall ∧ simpleHall < (22.4 : ℝ) := by
  unfold simpleHall; constructor <;> norm_num

theorem simple_formula_outside_error_bar : (4 : ℝ) * rhoTop < simpleHall := by
  have h2 : rhoTop ≤ (4 + 1 : ℝ) := rhoTop_bar.2
  have h3 := simple_value.1
  linarith

/-! ## Nucleon -/

theorem rotor : (3 : ℝ) / 2 * (3 / 2 + 1) - 1 / 2 * (1 / 2 + 1) = 3 ∧
    (865.7 : ℝ) < 939 - 3 / 4 * ((1232 - 939) / 3) ∧ (939 : ℝ) - 3 / 4 * ((1232 - 939) / 3) < 865.8 ∧
    (1720 : ℝ) < 939 - 3 / 4 * ((1232 - 939) / 3) + 35 / 4 * ((1232 - 939) / 3) ∧
    (939 : ℝ) - 3 / 4 * ((1232 - 939) / 3) + 35 / 4 * ((1232 - 939) / 3) < 1721 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem moment_ratio : (1.42 : ℝ) < 1.87 / 1.31 ∧ (1.87 : ℝ) / 1.31 < 1.43 := by constructor <;> norm_num

axiom mu_p : ℝ
axiom mu_p_bar : (pm 2.792847 0.000001).mem mu_p

theorem skyrme_model_outside_error_bar : (0.66 : ℝ) * mu_p < 1.87 ∧ (1.87 : ℝ) < 0.68 * mu_p := by
  have h1 : (2.792847 - 0.000001 : ℝ) ≤ mu_p := mu_p_bar.1
  have h2 : mu_p ≤ (2.792847 + 0.000001 : ℝ) := mu_p_bar.2
  constructor <;> linarith

end

end WikiPhysics.SkyrmionTopology
