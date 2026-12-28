import WikiPhysics.Basic

/-!
# Constitutive equation (משוואה מכוננת)

Checks of the derivations and worked numbers in the article.

Exact statements:
* `uniaxial`: Hooke's law with moduli `l` (Lamé) and `G` under uniaxial stress gives `E = G(3l+2G)/(l+G)` and
  `ν = l/(2(l+G))`; `bulk_from_E_G`: `K = EG/(3(3G-E))`;
* `counting`: 81, 36 and 21 elastic constants;
* `maxwell_relaxation`, `kelvin_voigt_creep`: the solutions of the two spring-dashpot models;
* `tilted_flux`: response of a layered conductor to a field at 45° to the layers;
* `entropy_production`: positive conductivities give non-negative heating.

Experiment (one axiom):
* `K_W` with `K_W_bar`: bulk modulus of tungsten, 310 GPa (handbook value, from memory). The bar `±15 GPa` is **ours**.
* `two_constants_within_error_bar`: `K` computed from `E = 411` and `G = 161` GPa is inside.
* `one_constant_outside_error_bar`: the nineteenth-century one-constant theory (`l = G`, so `K = 5G/3`) is excluded.

Not checked here: material frame indifference, the reduction to two constants for an isotropic solid, the Drude model.
-/

namespace WikiPhysics.ConstitutiveEquation

noncomputable section

open Real

/-! ## Elastic moduli -/

/-- axial strain `a`, transverse strain `b`; the side stress vanishes when `b = -ν a`. -/
theorem uniaxial (l G a : ℝ) (h : l + G ≠ 0) :
    l * (a + 2 * (-(l / (2 * (l + G))) * a)) + 2 * G * (-(l / (2 * (l + G))) * a) = 0 ∧
    l * (a + 2 * (-(l / (2 * (l + G))) * a)) + 2 * G * a = G * (3 * l + 2 * G) / (l + G) * a := by
  constructor
  · field_simp; ring
  · field_simp; ring

theorem bulk_from_E_G (l G : ℝ) (hG : G ≠ 0) (h : l + G ≠ 0) :
    (3 * l + 2 * G) / 3 * (3 * (3 * G - G * (3 * l + 2 * G) / (l + G))) = G * (3 * l + 2 * G) / (l + G) * G := by
  field_simp
  ring

theorem counting : 3 ^ 4 = 81 ∧ 6 * 6 = 36 ∧ 6 * (6 + 1) / 2 = 21 := by norm_num

axiom K_W : ℝ
axiom K_W_bar : (pm 310 15).mem K_W

theorem two_constants_within_error_bar : (pm 310 15).mem (411 * 161 / (3 * (3 * 161 - 411))) := by
  constructor
  · show (310 - 15 : ℝ) ≤ _; norm_num
  · show _ ≤ (310 + 15 : ℝ); norm_num

theorem one_constant_outside_error_bar : (5 / 3 * 161 : ℝ) < K_W := by
  have h : (310 - 15 : ℝ) ≤ K_W := K_W_bar.1
  have : (5 / 3 * 161 : ℝ) < 269 := by norm_num
  linarith

/-! ## Viscoelastic models -/

theorem exp_decay (k t : ℝ) : HasDerivAt (fun t => exp (-k * t)) (-k * exp (-k * t)) t := by
  have h0 : HasDerivAt (fun t : ℝ => -k * t) (-k) t := by
    simpa using (hasDerivAt_id t).const_mul (-k)
  convert h0.exp using 1; ring

/-- Maxwell model at fixed strain: `σ'/E + σ/η = 0`. -/
theorem maxwell_relaxation (E η s₀ t : ℝ) (hE : E ≠ 0) (hη : η ≠ 0) :
    ∃ d, HasDerivAt (fun t => s₀ * exp (-(E / η) * t)) d t ∧ d / E + s₀ * exp (-(E / η) * t) / η = 0 := by
  refine ⟨_, (exp_decay (E / η) t).const_mul s₀, ?_⟩
  generalize exp (-(E / η) * t) = u
  field_simp
  ring

/-- Kelvin–Voigt model at fixed stress: `E ε + η ε' = σ`. -/
theorem kelvin_voigt_creep (E η s t : ℝ) (hE : E ≠ 0) (hη : η ≠ 0) :
    ∃ d, HasDerivAt (fun t => s / E * (1 - exp (-(E / η) * t))) d t ∧
      E * (s / E * (1 - exp (-(E / η) * t))) + η * d = s := by
  refine ⟨_, ((exp_decay (E / η) t).const_sub 1).const_mul (s / E), ?_⟩
  generalize exp (-(E / η) * t) = u
  field_simp
  ring

/-- `e^{-1}` is between 0.367 and 0.368. -/
theorem one_time : (0.367 : ℝ) < exp (-1) ∧ exp (-1) < (0.368 : ℝ) := by
  have h1 := exp_one_gt_d9; have h2 := exp_one_lt_d9
  have hp := exp_pos 1
  constructor
  · rw [exp_neg, lt_inv_comm₀ (by norm_num) hp]; norm_num; linarith
  · rw [exp_neg, inv_lt_comm₀ hp (by norm_num)]; norm_num; linarith

/-! ## Anisotropic conduction -/

/-- conductivities 100 along the layers and 1 across, layers at 45° to a unit field along `x`. -/
theorem tilted_flux : (100 * (1 / 2) + 1 * (1 / 2) : ℝ) = 50.5 ∧ (100 * (1 / 2) - 1 * (1 / 2) : ℝ) = 49.5 := by norm_num

theorem entropy_production (s₁ s₂ e₁ e₂ : ℝ) (h1 : 0 ≤ s₁) (h2 : 0 ≤ s₂) : 0 ≤ s₁ * e₁ ^ 2 + s₂ * e₂ ^ 2 := by
  positivity

/-- relaxation time in copper from `σ = n e² τ/m`: about 2.5e-14 s. -/
theorem copper_time : (2.4e-14 : ℝ) < 5.96e7 * 9.109e-31 / (8.49e28 * 1.602e-19 ^ 2) ∧
    (5.96e7 * 9.109e-31 / (8.49e28 * 1.602e-19 ^ 2) : ℝ) < (2.6e-14 : ℝ) := by norm_num

end

end WikiPhysics.ConstitutiveEquation
