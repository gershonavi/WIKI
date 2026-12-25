import WikiPhysics.Basic

/-!
# Blazed grating (סריג בלייז)

Experimental input: the sodium D lines as quoted in the article (NIST
Atomic Spectra Database values),
`D2 = 588.9950954 nm`, `D1 = 589.5924237 nm`; we use a bar of ±0.00001 nm,
far wider than the NIST uncertainty.

The quantitative check is the Rayleigh resolving criterion `λ/Δλ ≤ R = mN`:
a first-order grating with `N = 1000` illuminated lines resolves the doublet
for every value inside the bars (`resolves_with_1000_lines`), and one with
`N = 900` does not (`fails_with_900_lines`).  This is a criterion check on
measured line positions, not a measurement of grating efficiency.

Exact algebra: the Littrow blaze condition for 1200 lines/mm at 500 nm
(`sin θ_B = 0.3`), the general blaze identity
`sin α + sin(2θ_B - α) = 2 sin θ_B cos(α - θ_B)`, the Littrow angular
dispersion `m/(d cos θ) = 2 tan θ/λ`, the scalar efficiency `(2/π)² ≈ 0.405`
at twice the blaze wavelength, and the order number ≈ 103 of an R2 echelle
(31.6 grooves/mm) at 550 nm.
-/

namespace WikiPhysics.BlazedGrating

open WikiPhysics

def D2_bar : Bar := pm 588.9950954 0.00001
def D1_bar : Bar := pm 589.5924237 0.00001
axiom lamD2 : ℝ
axiom lamD2_in : D2_bar.mem lamD2
axiom lamD1 : ℝ
axiom lamD1_in : D1_bar.mem lamD1

/-- Required resolving power `λ̄/Δλ` of the doublet. -/
noncomputable def required (l1 l2 : ℝ) : ℝ := ((l1 + l2) / 2) / (l1 - l2)

lemma required_bounds (l1 l2 : ℝ) (h1 : D1_bar.mem l1) (h2 : D2_bar.mem l2) :
    950 < required l1 l2 ∧ required l1 l2 < 1000 := by
  obtain ⟨a1, a2⟩ := h1; obtain ⟨b1, b2⟩ := h2
  simp only [D1_bar, D2_bar, pm] at a1 a2 b1 b2
  have hpos : 0 < l1 - l2 := by linarith
  unfold required
  constructor
  · rw [lt_div_iff₀ hpos]; linarith
  · rw [div_lt_iff₀ hpos]; linarith

/-- First order, 1000 lines: `R = 1000` exceeds the required ≈ 987. -/
theorem resolves_with_1000_lines : required lamD1 lamD2 < 1 * 1000 := by
  have := (required_bounds lamD1 lamD2 lamD1_in lamD2_in).2; linarith

lemma required_gt_980 (l1 l2 : ℝ) (h1 : D1_bar.mem l1) (h2 : D2_bar.mem l2) :
    980 < required l1 l2 := by
  obtain ⟨a1, a2⟩ := h1; obtain ⟨b1, b2⟩ := h2
  simp only [D1_bar, D2_bar, pm] at a1 a2 b1 b2
  have hpos : 0 < l1 - l2 := by linarith
  unfold required
  rw [lt_div_iff₀ hpos]; linarith

/-- First order, 900 lines: `R = 900` is not enough. -/
theorem fails_with_900_lines : (1 * 900 : ℝ) < required lamD1 lamD2 := by
  have := required_gt_980 lamD1 lamD2 lamD1_in lamD2_in; linarith

/-- Littrow blaze for 1200 lines/mm (`d = 10⁶/1200 nm`) at 500 nm, first order. -/
theorem littrow_1200_500 : (1 : ℝ) * 500 / (2 * (1e6 / 1200)) = 0.3 := by norm_num

/-- General blaze identity: `sin α + sin(2θ - α) = 2 sin θ cos(α - θ)`. -/
theorem blaze_identity (α θ : ℝ) :
    Real.sin α + Real.sin (2 * θ - α) = 2 * Real.sin θ * Real.cos (α - θ) := by
  have h1 : Real.sin α = Real.sin (θ - (θ - α)) := by congr 1; ring
  have h2 : Real.sin (2 * θ - α) = Real.sin (θ + (θ - α)) := by congr 1; ring
  have h3 : Real.cos (α - θ) = Real.cos (θ - α) := by
    rw [← Real.cos_neg]; congr 1; ring
  rw [h1, h2, h3, Real.sin_sub, Real.sin_add]
  ring

/-- Littrow angular dispersion: if `2 d sin θ = m λ` then `m/(d cos θ) = 2 tan θ/λ`. -/
theorem littrow_dispersion (d θ m lam : ℝ) (hd : 0 < d) (hl : 0 < lam)
    (hc : Real.cos θ ≠ 0) (h : 2 * d * Real.sin θ = m * lam) :
    m / (d * Real.cos θ) = 2 * Real.tan θ / lam := by
  rw [Real.tan_eq_sin_div_cos]
  have hm : m = 2 * d * Real.sin θ / lam := by field_simp; linarith
  rw [hm]
  field_simp

/-- Scalar efficiency of the first order at `λ = 2λ_B`: `sinc²(π/2) = 4/π² ∈ (0.405, 0.406)`. -/
theorem efficiency_at_twice_blaze :
    (0.405:ℝ) < (Real.sin (Real.pi/2) / (Real.pi/2)) ^ 2 ∧
    (Real.sin (Real.pi/2) / (Real.pi/2)) ^ 2 < 0.406 := by
  rw [Real.sin_pi_div_two]
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have hp : 0 < Real.pi := Real.pi_pos
  have he : (1 / (Real.pi/2)) ^ 2 = 4 / Real.pi ^ 2 := by field_simp; ring
  rw [he]
  have hs1 : (3.1415:ℝ) ^ 2 < Real.pi ^ 2 := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
  have hs2 : Real.pi ^ 2 < (3.1416:ℝ) ^ 2 := pow_lt_pow_left₀ h2 hp.le (by norm_num)
  have hpos : 0 < Real.pi ^ 2 := by positivity
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

/-- R2 echelle (`tan θ_B = 2`, so `sin θ_B = 2/√5`), 31.6 grooves/mm
(`d = 1000/31.6 μm`), Littrow at 0.55 μm: order `m = 2 d sin θ_B / λ ∈ (102, 104)`. -/
theorem echelle_order :
    (102:ℝ) < 2 * (1000 / 31.6) * (2 / Real.sqrt 5) / 0.55 ∧
    2 * (1000 / 31.6) * (2 / Real.sqrt 5) / 0.55 < 104 := by
  have h1 : (2.236:ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : Real.sqrt 5 < (2.2361:ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs : 0 < Real.sqrt 5 := by linarith
  have he : 2 * (1000 / 31.6) * (2 / Real.sqrt 5) / 0.55 = (4000 / (31.6 * 0.55)) / Real.sqrt 5 := by
    field_simp
    norm_num
  rw [he]
  constructor
  · rw [lt_div_iff₀ hs]; nlinarith
  · rw [div_lt_iff₀ hs]; nlinarith

end WikiPhysics.BlazedGrating
