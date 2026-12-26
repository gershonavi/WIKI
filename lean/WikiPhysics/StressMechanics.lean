import WikiPhysics.Basic

/-!
# Stress (mechanics) (מאמץ (מכניקה))

**No experimental axiom.** The examples (a loaded rod, a beverage can, a beam, the ocean
floor) use round engineering inputs; they illustrate the formulas, not a measurement.

Exact derivations:
* `plane_rotation`: on a plane whose normal makes angle θ with x, the normal stress
  `σx cos²θ + σy sin²θ + 2τ sinθ cosθ` equals `(σx+σy)/2 + (σx−σy)/2 cos2θ + τ sin2θ`, and the
  shear `−(σx−σy) sinθ cosθ + τ(cos²θ − sin²θ)` equals `−(σx−σy)/2 sin2θ + τ cos2θ`;
* `mohr_circle`: `(σn − c)² + τn² = R²` for every θ, with `c = (σx+σy)/2`,
  `R² = ((σx−σy)/2)² + τ²`;
* `principal_2d`: `λ = c ± R` are roots of `(λ − σx)(λ − σy) − τ² = 0`;
* `hoop_stress`: force balance `2σt = 2pr` gives `σ = pr/t`; `axial_stress`: `σ·2πrt = pπr²`
  gives `σ = pr/(2t)`;
* `cube_moment`: the moment balance of a cube of side a about its centre, with shear forces
  `τxy a²` and `τyx a²` on lever arms `a/2`, forces `τxy = τyx`.

Numbers (MPa unless stated):
* `mohr_example`: σx = 80, σy = 20, τ = 40 gives c = 50, R = 50, principal stresses 100 and 0;
* `principal_3d_example`: for the tensor [[50,30,0],[30,−20,0],[0,0,10]], the invariants are
  I₁ = 40, I₂ = −1600, I₃ = −19000, and `15 ± √2125` are the in-plane principal values;
* `von_mises_example`: `½[70² + 30² + 40²] + 3·30² = 80²`;
* `rod_example`: 10 kN on a 10 mm rod gives `10000/(π·25) ∈ (127.3, 127.4)` MPa;
* `can_example`: `0.25·33/0.1 = 82.5` and `0.25·33/0.2 = 41.25`;
* `beam_example`: `M c/I = 5e6·50/(50·100³/12) = 60`;
* `ocean_example`: `1025·9.81·4000 ∈ (40.2, 40.3)` MPa (in Pa: ×10⁶);
* `psi_value`: `0.45359237·9.80665/0.0254² ∈ (6894.75, 6894.76)` Pa.
-/

namespace WikiPhysics.StressMechanics

noncomputable section

theorem plane_rotation (sx sy t θ : ℝ) :
    sx * Real.cos θ ^ 2 + sy * Real.sin θ ^ 2 + 2 * t * Real.sin θ * Real.cos θ
      = (sx + sy) / 2 + (sx - sy) / 2 * Real.cos (2 * θ) + t * Real.sin (2 * θ) ∧
    -(sx - sy) * Real.sin θ * Real.cos θ + t * (Real.cos θ ^ 2 - Real.sin θ ^ 2)
      = -(sx - sy) / 2 * Real.sin (2 * θ) + t * Real.cos (2 * θ) := by
  have h1 := Real.sin_sq_add_cos_sq θ
  rw [Real.cos_two_mul, Real.sin_two_mul]
  constructor
  · linear_combination sy * h1
  · linear_combination (-t) * h1

theorem mohr_circle (sx sy t θ : ℝ) :
    ((sx + sy) / 2 + (sx - sy) / 2 * Real.cos (2 * θ) + t * Real.sin (2 * θ) - (sx + sy) / 2) ^ 2
      + (-(sx - sy) / 2 * Real.sin (2 * θ) + t * Real.cos (2 * θ)) ^ 2
      = ((sx - sy) / 2) ^ 2 + t ^ 2 := by
  have h := Real.sin_sq_add_cos_sq (2 * θ)
  linear_combination (((sx - sy) / 2) ^ 2 + t ^ 2) * h

theorem principal_2d (sx sy t s : ℝ) (hs : s ^ 2 = ((sx - sy) / 2) ^ 2 + t ^ 2) :
    ((sx + sy) / 2 + s - sx) * ((sx + sy) / 2 + s - sy) - t ^ 2 = 0 ∧
    ((sx + sy) / 2 - s - sx) * ((sx + sy) / 2 - s - sy) - t ^ 2 = 0 := by
  constructor <;> linear_combination hs

theorem hoop_stress (σ t p r : ℝ) (ht : t ≠ 0) (h : 2 * σ * t = 2 * p * r) : σ = p * r / t := by
  rw [eq_div_iff ht]; linarith

theorem axial_stress (σ t p r : ℝ) (ht : t ≠ 0) (hr : r ≠ 0)
    (h : σ * (2 * Real.pi * r * t) = p * (Real.pi * r ^ 2)) : σ = p * r / (2 * t) := by
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have h2 : Real.pi * r * (σ * (2 * t) - p * r) = 0 := by linear_combination h
  have h3 : Real.pi * r ≠ 0 := mul_ne_zero hpi hr
  have h4 : σ * (2 * t) - p * r = 0 := by
    rcases mul_eq_zero.mp h2 with h5 | h5
    · exact absurd h5 h3
    · exact h5
  rw [eq_div_iff (mul_ne_zero two_ne_zero ht)]; linarith

theorem cube_moment (txy tyx a : ℝ) (ha : a ≠ 0)
    (h : 2 * (txy * a ^ 2) * (a / 2) - 2 * (tyx * a ^ 2) * (a / 2) = 0) : txy = tyx := by
  have h2 : a ^ 3 * (txy - tyx) = 0 := by linear_combination h
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact absurd (pow_eq_zero_iff (by norm_num) |>.mp h3) ha
  · linarith

theorem mohr_example : (80 + 20 : ℝ) / 2 = 50 ∧ ((80 - 20 : ℝ) / 2) ^ 2 + 40 ^ 2 = 50 ^ 2 ∧
    (50 : ℝ) + 50 = 100 ∧ (50 : ℝ) - 50 = 0 := by norm_num

theorem principal_3d_example :
    (50 : ℝ) + (-20) + 10 = 40 ∧
    (50 : ℝ) * (-20) + (-20) * 10 + 10 * 50 - 30 ^ 2 = -1600 ∧
    (10 : ℝ) * (50 * (-20) - 30 ^ 2) = -19000 ∧
    ∀ s : ℝ, s ^ 2 = 2125 → ((15 + s) - 50) * ((15 + s) + 20) - 30 ^ 2 = 0 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  intro s hs
  linear_combination hs

theorem von_mises_example : ((70 : ℝ) ^ 2 + 30 ^ 2 + 40 ^ 2) / 2 + 3 * 30 ^ 2 = 80 ^ 2 := by norm_num

theorem rod_example : (127.3 : ℝ) < 10000 / (Real.pi * 25) ∧ 10000 / (Real.pi * 25) < 127.4 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hpos : 0 < Real.pi * 25 := by positivity
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

theorem can_example : (0.25 : ℝ) * 33 / 0.1 = 82.5 ∧ (0.25 : ℝ) * 33 / (2 * 0.1) = 41.25 := by
  norm_num

theorem beam_example : (5e6 : ℝ) * 50 / (50 * 100 ^ 3 / 12) = 60 := by norm_num

theorem ocean_example : (40.2e6 : ℝ) < 1025 * 9.81 * 4000 ∧ (1025 : ℝ) * 9.81 * 4000 < 40.3e6 := by
  norm_num

theorem psi_value : (6894.75 : ℝ) < 0.45359237 * 9.80665 / 0.0254 ^ 2 ∧
    (0.45359237 : ℝ) * 9.80665 / 0.0254 ^ 2 < 6894.76 := by norm_num

end

end WikiPhysics.StressMechanics
