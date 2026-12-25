import WikiPhysics.Basic

/-!
# Borrmann effect (אפקט בורמן)

**No experimental axiom**: the original papers (Borrmann 1941/1950,
Campbell 1951) are not available to us with tabulated transmission values,
and the article's germanium example uses an illustrative `ε = 0.95`.

Exact checks:
* two-beam standing wave: `|e^{iφ} ± e^{iψ}|² = 2(1 ± cos(φ − ψ))`, and
  `1 − cos x = 2 sin²(x/2)` vanishes on the lattice planes `x = 2πn`;
* the gain of the weakly absorbed branch over normal absorption is
  `½ e^{−μ(1−ε)t} / e^{−μt} = ½ e^{μ ε t}`;
* the angular dependence `μ(η) = μ₀(1 − ε/√(1+η²))` is minimal at the Bragg
  angle `η = 0` and never below `μ₀(1 − ε)`;
* Bragg angle for Si(220) with Cu Kα: `sin θ_B = 1.5406/(2·5.431020511/√8) ∈ (0.401, 0.402)`.
-/

namespace WikiPhysics.BorrmannEffect

open Complex

/-- Standing-wave intensity of two equal plane waves. -/
theorem two_beam (φ ψ : ℝ) :
    Complex.normSq (Complex.exp (φ * I) + Complex.exp (ψ * I)) = 2 * (1 + Real.cos (φ - ψ)) := by
  rw [Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  rw [Real.cos_sub]
  nlinarith [Real.sin_sq_add_cos_sq φ, Real.sin_sq_add_cos_sq ψ]

theorem two_beam_minus (φ ψ : ℝ) :
    Complex.normSq (Complex.exp (φ * I) - Complex.exp (ψ * I)) = 2 * (1 - Real.cos (φ - ψ)) := by
  rw [Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  rw [Real.cos_sub]
  nlinarith [Real.sin_sq_add_cos_sq φ, Real.sin_sq_add_cos_sq ψ]

/-- Nodes on the planes: `1 − cos(2πn) = 0`. -/
theorem node_on_plane (n : ℤ) : 1 - Real.cos (2 * Real.pi * n) = 0 := by
  have : Real.cos (2 * Real.pi * n) = 1 := by
    rw [show 2 * Real.pi * (n:ℝ) = (n:ℝ) * (2 * Real.pi) by ring]
    exact Real.cos_int_mul_two_pi n
  linarith

/-- Gain of the α branch over normal absorption. -/
theorem borrmann_gain (μ ε t : ℝ) :
    (1 / 2 * Real.exp (-(μ * (1 - ε)) * t)) / Real.exp (-μ * t) = 1 / 2 * Real.exp (μ * ε * t) := by
  rw [mul_div_assoc, ← Real.exp_sub]; congr 2; ring

/-- Angular dependence: the effective absorption is minimal at the Bragg angle. -/
theorem min_at_bragg (μ ε η : ℝ) (hμ : 0 ≤ μ) (hε : 0 ≤ ε) :
    μ * (1 - ε) ≤ μ * (1 - ε / Real.sqrt (1 + η ^ 2)) := by
  have hs : 1 ≤ Real.sqrt (1 + η ^ 2) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; nlinarith [sq_nonneg η]
  have : ε / Real.sqrt (1 + η ^ 2) ≤ ε := div_le_self hε hs
  nlinarith

/-- Si(220), Cu Kα: `sin θ_B = λ√8/(2a)`. -/
theorem si220_bragg :
    (0.401:ℝ) < 1.5406 * Real.sqrt 8 / (2 * 5.431020511) ∧ 1.5406 * Real.sqrt 8 / (2 * 5.431020511) < 0.402 := by
  have h1 : (2.828:ℝ) < Real.sqrt 8 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : Real.sqrt 8 < (2.8285:ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith

end WikiPhysics.BorrmannEffect
