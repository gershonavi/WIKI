import Mathlib

/-!
# Adiabatic invariant (אינווריאנט אדיאבטי)

What is checked:
* `osc_average`: `m ω ω̇ · E/(m ω²) = (ω̇/ω) E` (the averaged energy equation).
* `osc_invariant`: if `E(t) = c·ω(t)` then `d/dt (E/ω) = 0` along any differentiable `ω > 0`
  (stated as: `E/ω` is the constant `c`), and `ellipse_area_sq`:
  `π² · (2E/(mω²)) · (2mE) = (2πE/ω)²`, so the phase-space area is `J = 2πE/ω`.
* `general_cancel`: `T·(ld·A) + (−T A)·ld = 0` (ld = dλ/dt), the cancellation in the general proof.
* `pendulum_freq`, `pendulum_amp`: shortening 1 m → 0.25 m doubles ω, and
  `θ₁² = 25·4^{3/2} = 200` with `14.14 < √200 < 14.15`.
* `box_update`: `dv/v = −dL/L` from `dv = u v dt/L`, `dL = −u dt`, i.e. `d(vL) = 0` to first order.
* `gas_compression`: `T₂ = 300·2^{2/3}`: `(476/300)³ < 4 < (477/300)³`.
* `gyration_action`: `2π r m v − q π r² B = π m² v²/(q B)` for `r = m v/(q B)`, and
  `action_mu`: `π m² v²/(q B) = (2π m/q) · (m v²/(2B))`.
* `loss_cone`: for mirror ratio 4, `sin²α = 1/4` gives `cos α = √3/2` and the escaping fraction
  `1 − √3/2` lies between 0.133 and 0.134.
* `planck_levels`: `2π E/ω = n h` gives `E = n (h/2π) ω`.
* `box_level`: `E₃ L² = 9π²ħ²/(2m)`, independent of `L`.

**No experimental axiom.** The article contains no measured quantity: all numbers are
illustrative inputs (pendulum lengths, a 300 K gas, a mirror ratio of 4). The `*_within_error_bar`
convention therefore does not apply.

Not checked: the averaging argument's error estimate, the exponential smallness of `ΔJ`,
the numerical simulation in the figure, and the quantum adiabatic theorem.
-/

namespace WikiPhysics.AdiabaticInvariant

noncomputable section

theorem osc_average (m ω ω' E : ℝ) (hm : m ≠ 0) (hω : ω ≠ 0) :
    m * ω * ω' * (E / (m * ω ^ 2)) = ω' / ω * E := by
  first | (field_simp; ring) | field_simp

theorem osc_invariant (c ω : ℝ) (hω : ω ≠ 0) : c * ω / ω = c := by
  first | field_simp | (field_simp; ring) | exact mul_div_cancel_right₀ c hω

theorem ellipse_area_sq (m ω E : ℝ) (hm : m ≠ 0) (hω : ω ≠ 0) :
    Real.pi ^ 2 * (2 * E / (m * ω ^ 2)) * (2 * m * E) = (2 * Real.pi * E / ω) ^ 2 := by
  first | (field_simp; ring) | field_simp

theorem general_cancel (T ld A : ℝ) : T * (ld * A) + (-(T * A)) * ld = 0 := by ring

theorem pendulum_freq : Real.sqrt (1 / 0.25) = 2 := by
  rw [show (1 : ℝ) / 0.25 = 2 ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

theorem pendulum_amp :
    (5 : ℝ) ^ 2 * 8 = 200 ∧ (14.14 : ℝ) < Real.sqrt 200 ∧ Real.sqrt 200 < 14.15 := by
  refine ⟨by norm_num, ?_, ?_⟩
  · rw [show (14.14 : ℝ) = Real.sqrt (14.14 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [show (14.15 : ℝ) = Real.sqrt (14.15 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

theorem box_update (u v L dt : ℝ) (hv : v ≠ 0) (hL : L ≠ 0) :
    (u * v * dt / L) / v = -((-(u * dt)) / L) := by
  first | (field_simp; ring) | field_simp

theorem gas_compression : ((476 : ℝ) / 300) ^ 3 < 4 ∧ 4 < ((477 : ℝ) / 300) ^ 3 := by
  constructor <;> norm_num

theorem gyration_action (m v q B : ℝ) (hq : q ≠ 0) (hB : B ≠ 0) :
    2 * Real.pi * (m * v / (q * B)) * m * v - q * Real.pi * (m * v / (q * B)) ^ 2 * B
      = Real.pi * m ^ 2 * v ^ 2 / (q * B) := by
  first | (field_simp; ring) | field_simp

theorem action_mu (m v q B : ℝ) (hq : q ≠ 0) (hB : B ≠ 0) :
    Real.pi * m ^ 2 * v ^ 2 / (q * B) = 2 * Real.pi * m / q * (m * v ^ 2 / (2 * B)) := by
  first | (field_simp; ring) | field_simp

theorem loss_cone :
    1 - (1 / 4 : ℝ) = (Real.sqrt 3 / 2) ^ 2 ∧
      (0.133 : ℝ) < 1 - Real.sqrt 3 / 2 ∧ 1 - Real.sqrt 3 / 2 < (0.134 : ℝ) := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  refine ⟨?_, ?_, ?_⟩
  · rw [div_pow, h3]; norm_num
  · nlinarith [h3, hs]
  · nlinarith [h3, hs]

theorem planck_levels (E ω n h : ℝ) (hω : ω ≠ 0) (hpi : Real.pi ≠ 0)
    (hJ : 2 * Real.pi * E / ω = n * h) : E = n * (h / (2 * Real.pi)) * ω := by
  have hJ' : 2 * Real.pi * E = n * h * ω := by
    rw [div_eq_iff hω] at hJ; linarith
  have h2 : (2 * Real.pi) ≠ 0 := mul_ne_zero two_ne_zero hpi
  rw [show n * (h / (2 * Real.pi)) * ω = (n * h * ω) / (2 * Real.pi) by ring]
  rw [eq_div_iff h2]
  linarith

theorem box_level (ħ m L : ℝ) (hm : m ≠ 0) (hL : L ≠ 0) :
    9 * Real.pi ^ 2 * ħ ^ 2 / (2 * m * L ^ 2) * L ^ 2 = 9 * Real.pi ^ 2 * ħ ^ 2 / (2 * m) := by
  first | (field_simp; ring) | field_simp

end

end WikiPhysics.AdiabaticInvariant
