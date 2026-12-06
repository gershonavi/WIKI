import WikiPhysics.Basic

/-!
# Negative-index metamaterial (מטא-חומר בעל מקדם שבירה שלילי)

* Plane wave E = E x̂, k = k ẑ: from k × E = ωμH, H_y = kE/(ωμ) and S_z = E H_y = kE²/(ωμ).
  If μ < 0 and energy flows forward (S_z > 0), then k < 0: a backward wave.
* Passive (lossy) medium: n = a + ib with Im n = b > 0. If n² = εμ = (−1 + iδ)² (ε = μ = −1 + iδ, δ > 0),
  then 2ab = −2δ, so a < 0: the physical root has negative real part.
* Energy density in a Drude medium: d(ωε)/dω = 1 + ω_p²/ω² > 0 even where ε < 0 (Veselago:
  negative index requires dispersion).
* Veselago lens and Pendry's perfect lens (evanescent amplitude restored exactly).
* Reversed Cherenkov: cos θ = 1/(nβ) < 0 for n < 0.
* Experiment: Shelby, Smith & Schultz, Science 292 (2001) 77: wedge of angle α with tan α = 1/3, so
  sin α = 1/√10; measured n = −2.7 ± 0.1 at 10.5 GHz. Teflon control (n = 1.4): sin θ = 1.4/√10, θ ≈ 26°.
  Every positive index is excluded.
-/

namespace WikiPhysics.NegativeIndexMetamaterial

open Real

theorem backward_wave (k ω μ : ℝ) (hω : 0 < ω) (hμ : μ < 0) (hS : 0 < k / (ω * μ)) : k < 0 := by
  have hm : ω * μ < 0 := mul_neg_of_pos_of_neg hω hμ
  rw [← div_mul_cancel₀ k (ne_of_lt hm)]
  exact mul_neg_of_pos_of_neg hS hm

/-- Real and imaginary parts of (a + ib)² = (−1 + iδ)². -/
theorem square_parts (a b δ : ℝ) :
    (a ^ 2 - b ^ 2 = 1 - δ ^ 2 ∧ 2 * a * b = -2 * δ) ↔
      (a ^ 2 - b ^ 2 = (-1) ^ 2 - δ ^ 2 ∧ 2 * a * b = 2 * (-1) * δ) := by
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem passive_root_negative (a b δ : ℝ) (hb : 0 < b) (hδ : 0 < δ) (h : 2 * a * b = -2 * δ) : a < 0 := by
  by_contra ha; push_neg at ha
  nlinarith [mul_nonneg ha hb.le]

theorem drude_energy_derivative (ωp ω : ℝ) (hω : ω ≠ 0) :
    HasDerivAt (fun w => w - ωp ^ 2 * w⁻¹) (1 + ωp ^ 2 / ω ^ 2) ω := by
  have h := (hasDerivAt_id' ω).sub ((hasDerivAt_inv hω).const_mul (ωp ^ 2))
  convert h using 1
  ring

theorem drude_energy_positive (ωp ω : ℝ) (hω : ω ≠ 0) : 0 < 1 + ωp ^ 2 / ω ^ 2 := by positivity

theorem chiral_negative (s κ : ℝ) (h : s < κ) : s - κ < 0 := by linarith

/-- Veselago lens with n = −1: a ray leaving the source at slope t returns to the axis after
a (air) + d (slab, slope −t) + (d − a) (air). -/
theorem veselago_lens (a d t : ℝ) : a * t + d * (-t) + (d - a) * t = 0 := by ring

/-- Perfect lens: e^{−κa} · e^{κd} · e^{−κ(d−a)} = 1. -/
theorem perfect_lens (κ a d : ℝ) :
    Real.exp (-(κ * a)) * Real.exp (κ * d) * Real.exp (-(κ * (d - a))) = 1 := by
  rw [← Real.exp_add, ← Real.exp_add, show -(κ * a) + κ * d + -(κ * (d - a)) = 0 by ring, Real.exp_zero]

theorem reversed_cherenkov (n β : ℝ) (hn : n < 0) (hβ : 0 < β) : 1 / (n * β) < 0 :=
  div_neg_of_pos_of_neg one_pos (mul_neg_of_neg_of_pos hn hβ)

/-! ## The 2001 wedge experiment -/

/-- tan α = 1/3 ⇒ sin α = 1/√(1 + 3²) = 1/√10. -/
theorem sqrt10 : 3.162 < √(10 : ℝ) ∧ √(10 : ℝ) < 3.163 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

axiom n_meas : ℝ
axiom n_bar : (pm (-2.7) 0.1).mem n_meas

theorem exit_sine (n : ℝ) (h : (pm (-2.7) 0.1).mem n) : -0.886 < n / √10 ∧ n / √10 < -0.821 := by
  obtain ⟨h1, h2⟩ := h
  norm_num at h1 h2
  obtain ⟨s1, s2⟩ := sqrt10
  have hpos : (0 : ℝ) < √10 := by positivity
  constructor
  · rw [lt_div_iff₀ hpos]; linarith
  · rw [div_lt_iff₀ hpos]; linarith

theorem teflon_exit_sine : 0.442 < (1.4 : ℝ) / √10 ∧ (1.4 : ℝ) / √10 < 0.443 := by
  obtain ⟨s1, s2⟩ := sqrt10
  have hpos : (0 : ℝ) < √10 := by positivity
  constructor
  · rw [lt_div_iff₀ hpos]; linarith
  · rw [div_lt_iff₀ hpos]; linarith

theorem negative_index_within_error_bar (n : ℝ) (h : (pm (-2.7) 0.1).mem n) : n < 0 := by
  obtain ⟨_, h2⟩ := h; norm_num at h2; linarith

theorem positive_index_excluded (n : ℝ) (hn : 0 < n) : ¬ (pm (-2.7) 0.1).mem n := by
  rintro ⟨_, h2⟩; norm_num at h2; linarith

/-! ## Worked examples (rule 2א) -/

/-- Veselago lens (n = −1, slab thickness d, source at a < d in front): the internal focus is a
    inside the slab, the final image d − a behind it, so the source–image distance is 2d. -/
theorem veselago_total (a d : ℝ) : a + d + (d - a) = 2 * d := by ring

theorem veselago_example : (4 : ℝ) + 10 + (10 - 4) = 20 ∧ (10 : ℝ) - 4 = 6 := by norm_num

/-- Snell with n₂ = −n₁: the refracted angle is the negative of the incident one. -/
theorem snell_negative (θ : ℝ) : 1 * Real.sin θ = (-1) * Real.sin (-θ) := by
  rw [Real.sin_neg]; ring

/-- Shelby–Smith–Schultz prism, wedge angle α with tan α = 1/3, so sin²α = 1/10.
    With n = −2.7 the exit angle has sin²β = 0.729 (β ≈ −58.6°); with Teflon (n = 1.4), 0.196 (β ≈ 26.3°). -/
theorem prism_sin_sq : (1 / 3 : ℝ) ^ 2 / (1 + (1 / 3) ^ 2) = 1 / 10 ∧
    (-2.7 : ℝ) ^ 2 * (1 / 10) = 0.729 ∧ (1.4 : ℝ) ^ 2 * (1 / 10) = 0.196 := by norm_num

end WikiPhysics.NegativeIndexMetamaterial
