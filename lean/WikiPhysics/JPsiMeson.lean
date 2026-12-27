import WikiPhysics.Basic

/-!
# The J/ψ meson (מזון J/ψ)

Measured inputs (PDG 2025), as axioms with the published one-sigma bars:
* `Γ(μμ)/Γ(ee) = 1.0016 ± 0.0031`;
* total width `92.6 ± 1.7 keV`.
The ratio `B(γ* → hadrons)/B(μμ)` is formed from the PDG branching fractions 13.46 ± 0.07 % and
5.961 ± 0.033 %; its bar ±0.05 is **ours**, wider than simple propagation (±0.017).

Theory:
* lepton universality with the phase-space factor `√(1−4r)(1+2r)`: inside the bar;
* quark counting without colour (2/3): outside the bar; with three colours (2) the leading order is
  also outside, as the article says, since gluon radiation adds about 10 %;
* the width follows from `Γ_ee/B_ee` (this is how it is measured: a consistency check, not a prediction).
Also: Breit–Wigner peak and area, `α_s³` from the three-gluon rate, the variational size,
and the screening condition. The three-gluon formula and the Van Royen–Weisskopf formula are
taken as given and are not derived here.
-/

namespace WikiPhysics.JPsiMeson

open Real

noncomputable section

/-! ## Lepton universality -/

axiom ratioMuE : ℝ
/-- PDG 2025: 1.0016 ± 0.0031 -/
axiom ratioMuE_bar : (pm 1.0016 0.0031).mem ratioMuE

def phaseSpace (r : ℝ) : ℝ := √(1 - 4 * r) * (1 + 2 * r)
def rMu : ℝ := (105.66 / 3096.9) ^ 2

/-- the first-order terms cancel: `phaseSpace² = 1 − 12 r² − 16 r³` -/
theorem phaseSpace_sq (r : ℝ) (h : 4 * r ≤ 1) :
    phaseSpace r ^ 2 = 1 - 12 * r ^ 2 - 16 * r ^ 3 := by
  unfold phaseSpace
  rw [mul_pow, Real.sq_sqrt (by linarith)]; ring

theorem phaseSpace_mu : 0.9999 < phaseSpace rMu ∧ phaseSpace rMu < 1 := by
  have hs := phaseSpace_sq rMu (by unfold rMu; norm_num)
  have hp : 0 ≤ phaseSpace rMu := by
    unfold phaseSpace rMu; positivity
  have h1 : (0.9999 : ℝ) ^ 2 < phaseSpace rMu ^ 2 := by rw [hs]; unfold rMu; norm_num
  have h2 : phaseSpace rMu ^ 2 < 1 ^ 2 := by rw [hs]; unfold rMu; norm_num
  exact ⟨lt_of_pow_lt_pow_left₀ 2 hp h1, lt_of_pow_lt_pow_left₀ 2 (by norm_num) h2⟩

theorem universality_within_error_bar : (pm 1.0016 0.0031).mem (phaseSpace rMu) := by
  have h := phaseSpace_mu
  constructor
  · show (1.0016 : ℝ) - 0.0031 ≤ _
    linarith [h.1]
  · show _ ≤ (1.0016 : ℝ) + 0.0031
    linarith [h.2]

/-! ## Colour counting -/

axiom ratioHad : ℝ
/-- 13.46/5.961 = 2.258; the bar ±0.05 is ours -/
axiom ratioHad_bar : (pm 2.258 0.05).mem ratioHad

theorem ratioHad_center : |(13.46 : ℝ) / 5.961 - 2.258| < 0.001 := by rw [abs_lt]; constructor <;> norm_num
def quarkSum (colours : ℝ) : ℝ := colours * ((2 / 3) ^ 2 + (1 / 3) ^ 2 + (1 / 3) ^ 2)
theorem three_colours : quarkSum 3 = 2 := by unfold quarkSum; norm_num
theorem no_colour_outside_error_bar : quarkSum 1 < ratioHad := by
  have h : (2.258 : ℝ) - 0.05 ≤ ratioHad := ratioHad_bar.1
  unfold quarkSum; norm_num at h ⊢; linarith
theorem leading_order_below : quarkSum 3 < ratioHad := by
  have h : (2.258 : ℝ) - 0.05 ≤ ratioHad := ratioHad_bar.1
  rw [three_colours]; norm_num at h; linarith
/-- first gluon correction with `α_s = 0.3` -/
theorem with_gluon : 2.19 < 2 * (1 + 0.3 / π) ∧ 2 * (1 + 0.3 / π) < 2.192 := by
  have h1 := Real.pi_gt_d4; have h2 := Real.pi_lt_d4
  norm_num at h1 h2
  have hp := Real.pi_pos
  have a : (0.095 : ℝ) < 0.3 / π := by rw [lt_div_iff₀ hp]; nlinarith
  have b : 0.3 / π < (0.096 : ℝ) := by rw [div_lt_iff₀ hp]; nlinarith
  constructor <;> linarith

/-! ## Width and lifetime -/

axiom width : ℝ
/-- PDG 2025: 92.6 ± 1.7 keV -/
axiom width_bar : (pm 92.6 1.7).mem width
theorem width_from_ee_within_error_bar : (pm 92.6 1.7).mem (5.53 / 0.05971) := by
  constructor
  · show (92.6 : ℝ) - 1.7 ≤ _
    norm_num
  · show _ ≤ (92.6 : ℝ) + 1.7
    norm_num
/-- `ħ/Γ` in units of 10⁻²¹ s, `ħ = 6.582e-22 MeV s` -/
theorem lifetime : |(6.582e-22 : ℝ) / 0.0926 - 7.1e-21| < 0.01e-21 := by
  rw [abs_lt]; constructor <;> norm_num
theorem threshold : 2 * (1864.84 : ℝ) = 3729.68 ∧ (3096.9 : ℝ) < 3729.68 ∧ (3729.68 : ℝ) < 3773.7 := by
  norm_num
theorem open_channel : |(27200 : ℝ) / 92.6 - 294| < 1 := by rw [abs_lt]; constructor <;> norm_num

/-! ## Resonance -/

def bw (M Γ B x : ℝ) : ℝ := 12 * π / M ^ 2 * B * ((Γ ^ 2 / 4) / ((x - M) ^ 2 + Γ ^ 2 / 4))
theorem bw_peak (M Γ B : ℝ) (hG : Γ ≠ 0) : bw M Γ B M = 12 * π / M ^ 2 * B := by
  unfold bw
  have : (Γ ^ 2 / 4) / ((M - M) ^ 2 + Γ ^ 2 / 4) = 1 := by
    rw [sub_self]; field_simp; ring
  rw [this, mul_one]
/-- area = peak × πΓ/2, and `B_ee Γ = Γ_ee` removes the total width -/
theorem area (M Γ Bee Bf : ℝ) :
    12 * π / M ^ 2 * (Bee * Bf) * (π * Γ / 2) = 6 * π ^ 2 / M ^ 2 * (Bee * Γ) * Bf := by ring
/-- peak in microbarn, all final states -/
theorem peak_value : 91 < 12 * π / 3.0969 ^ 2 * 389.4 * 0.0597 ∧
    12 * π / 3.0969 ^ 2 * 389.4 * 0.0597 < 92 := by
  have h1 := Real.pi_gt_d4; have h2 := Real.pi_lt_d4
  norm_num at h1 h2
  constructor <;> norm_num <;> nlinarith
theorem invariant_mass (E1 E2 c : ℝ) :
    (E1 + E2) ^ 2 - (E1 ^ 2 + E2 ^ 2 + 2 * E1 * E2 * c) = 2 * E1 * E2 * (1 - c) := by ring

/-! ## Strong coupling -/

/-- `α_s³ = ratio · 18π α² /(5(π²−9))` lies between `0.19³` and `0.20³` -/
theorem alpha_s : 0.19 ^ 3 * (5 * (π ^ 2 - 9)) < 10.735 * (18 * π) / 137.036 ^ 2 ∧
    10.735 * (18 * π) / 137.036 ^ 2 < 0.20 ^ 3 * (5 * (π ^ 2 - 9)) := by
  have h1 := Real.pi_gt_d4; have h2 := Real.pi_lt_d4
  norm_num at h1 h2
  constructor <;> norm_num <;> nlinarith
theorem charge_factor : (10 : ℝ) / (81 * (2 / 3) ^ 2) = 5 / 18 := by norm_num
theorem wave_at_origin : |(5.53e-6 : ℝ) * 9.591 / (4 * 5.325e-5 * (4 / 9)) - 0.56| < 0.001 := by
  rw [abs_lt]; constructor <;> norm_num
theorem hyperfine : |8 * (0.3 : ℝ) * 0.81 / (9 * 1.48 ^ 2) - 0.099| < 0.001 := by
  rw [abs_lt]; constructor <;> norm_num

/-! ## Variational size and screening -/

def dE (β : ℝ) : ℝ := 2 * β / 1.84 - 0.52 - 3 * 0.183 / (2 * β ^ 2)
theorem root_bracket : dE 0.83 < 0 ∧ 0 < dE 0.85 := by unfold dE; constructor <;> norm_num
theorem size : |(1.5 : ℝ) / 0.84 * 0.1973 - 0.35| < 0.005 ∧ |((0.84 : ℝ) / 1.84) ^ 2 - 0.21| < 0.002 := by
  constructor <;> rw [abs_lt] <;> constructor <;> norm_num

/-- negative variational energy ⇔ the quadratic condition -/
theorem bound_condition (m κ β μ : ℝ) (hm : 0 < m) (hb : 0 < β) (hμ : 0 < μ) :
    β ^ 2 / m - 4 * κ * β ^ 3 / (2 * β + μ) ^ 2 < 0 ↔ (2 * β + μ) ^ 2 < 4 * κ * m * β := by
  have hs : 0 < (2 * β + μ) ^ 2 := by positivity
  rw [sub_neg, div_lt_div_iff₀ hm hs]
  constructor
  · intro h
    have h' : β ^ 2 * (2 * β + μ) ^ 2 < β ^ 2 * (4 * κ * m * β) := by linarith [h]
    exact lt_of_mul_lt_mul_left h' (by positivity)
  · intro h
    have := mul_lt_mul_of_pos_left h (show 0 < β ^ 2 by positivity)
    linarith
/-- the best choice is `β = μ/2`, and the condition is `μ < κ m / 2` -/
theorem screening (m κ μ : ℝ) (hμ : 0 < μ) (h : μ < κ * m / 2) :
    (2 * (μ / 2) + μ) ^ 2 < 4 * κ * m * (μ / 2) := by nlinarith
theorem screening_min (β μ : ℝ) : 8 * μ * β ≤ (2 * β + μ) ^ 2 := by nlinarith [sq_nonneg (2 * β - μ)]
theorem bohr_radius : |(2 : ℝ) / (0.52 * 1.84) * 0.1973 - 0.41| < 0.005 := by
  rw [abs_lt]; constructor <;> norm_num

end

end WikiPhysics.JPsiMeson
