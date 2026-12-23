import WikiPhysics.Basic

/-!
# The Abraham–Lorentz force — the time scale τ₀ and two worked examples

* Experimental axiom: classical electron radius, CODATA 2018:
  r_e = (2.8179403262 ± 0.0000000013)·10⁻¹⁵ m.
* Within: r_e = e²/(4πε₀mₑc²) with the exact e and c and the CODATA 2018 central values of
  ε₀ and mₑ (π as a hypothesis to 11 digits) lies in the bar. Honest caveat: CODATA obtains r_e
  from the same constants (via α), so this is a consistency check, not an independent test.
* Propagated: τ₀ = μ₀q²/(6πmc) = 2r_e/(3c) lies in [6.266424, 6.266426]·10⁻²⁴ s for every r_e in
  the bar; the electron's classical line width Δλ = 2πcτ₀ = (4π/3)r_e lies in
  [1.18037, 1.18038]·10⁻¹⁴ m; for an electron circling in B = 1 T, ω_c²τ₀ (the velocity decay rate)
  lies in [0.19384, 0.19386] s⁻¹. These propagate the bar; they do not test the force itself.
* Excluded: τ₀ = r_e/c (dropping the factor 2/3).
* Calculations: the non-runaway solution of τ₀ẇ − w = −F/m for a constant force, and the
  algebra showing Dirac's force is orthogonal to the four-momentum.
-/

namespace WikiPhysics.AbrahamLorentzForce

axiom rE : ℝ
axiom codata2018_re : (pm 2.8179403262e-15 0.0000000013e-15).mem rE

noncomputable def reFromConstants (p : ℝ) : ℝ :=
  (1.602176634e-19) ^ 2 / (4 * p * 8.8541878128e-12 * 9.1093837015e-31 * 299792458 ^ 2)

theorem re_within_error_bar (p : ℝ) (hp : 3.14159265358 < p ∧ p < 3.14159265359) :
    (pm 2.8179403262e-15 0.0000000013e-15).mem (reFromConstants p) := by
  unfold reFromConstants pm Bar.mem
  obtain ⟨h1, h2⟩ := hp
  have hpos : 0 < 4 * p * 8.8541878128e-12 * 9.1093837015e-31 * 299792458 ^ 2 := by positivity
  constructor
  · rw [le_div_iff₀ hpos]; nlinarith
  · rw [div_le_iff₀ hpos]; nlinarith

/-- τ₀ = 2 r_e /(3c). -/
noncomputable def tau0 (r : ℝ) : ℝ := 2 * r / (3 * 299792458)

theorem tau0_within (r : ℝ) (hr : (pm 2.8179403262e-15 0.0000000013e-15).mem r) :
    6.266424e-24 ≤ tau0 r ∧ tau0 r ≤ 6.266426e-24 := by
  unfold tau0; unfold pm Bar.mem at hr; obtain ⟨h1, h2⟩ := hr
  constructor
  · rw [le_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_le_iff₀ (by norm_num)]; nlinarith

theorem tau0_electron : 6.266424e-24 ≤ tau0 rE ∧ tau0 rE ≤ 6.266426e-24 := tau0_within rE codata2018_re

/-- Dropping the 2/3 gives r_e/c ≈ 9.40·10⁻²⁴ s, outside the propagated interval. -/
theorem missing_two_thirds_excluded (r : ℝ) (hr : (pm 2.8179403262e-15 0.0000000013e-15).mem r) :
    6.266426e-24 < r / 299792458 := by
  unfold pm Bar.mem at hr; obtain ⟨h1, _⟩ := hr
  rw [lt_div_iff₀ (by norm_num)]; nlinarith

/-- Classical line width (4π/3) r_e. -/
theorem linewidth (p r : ℝ) (hp : 3.14159265358 < p ∧ p < 3.14159265359)
    (hr : (pm 2.8179403262e-15 0.0000000013e-15).mem r) :
    1.18037e-14 ≤ 4 * p / 3 * r ∧ 4 * p / 3 * r ≤ 1.18038e-14 := by
  unfold pm Bar.mem at hr; obtain ⟨h1, h2⟩ := hp; obtain ⟨h3, h4⟩ := hr
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left h3 (by linarith : (0:ℝ) ≤ p)]

/-- Cyclotron cooling in 1 T: ω_c = e/mₑ (rad/s per tesla), rate ω_c²τ₀. -/
theorem cyclotron_rate (t : ℝ) (ht : 6.266424e-24 ≤ t ∧ t ≤ 6.266426e-24) :
    0.19384 ≤ (1.602176634e-19 / 9.1093837015e-31) ^ 2 * t ∧
      (1.602176634e-19 / 9.1093837015e-31) ^ 2 * t ≤ 0.19386 := by
  obtain ⟨h1, h2⟩ := ht; constructor <;> nlinarith

/-- Constant force F: w = F/m solves τ₀ẇ − w = −F/m (ẇ = 0); the runaway part C·e^{t/τ₀} is extra. -/
theorem constant_force_solution (t0 F m : ℝ) (hm : m ≠ 0) : t0 * 0 - F / m = -(F / m) := by ring

/-- Dirac's bracket is orthogonal to p: with p·p = −m²c² (signature − + + +) and
p·p̈ = −ṗ·ṗ, the combination p·p̈ − (p·p)(ṗ·ṗ)/(m²c²) vanishes. -/
theorem dirac_orthogonal (m c pdd : ℝ) (hm : m ≠ 0) (hc : c ≠ 0) :
    -pdd - (-(m ^ 2 * c ^ 2)) * pdd / (m ^ 2 * c ^ 2) = 0 := by
  have h : m ^ 2 * c ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hm) (pow_ne_zero 2 hc)
  rw [neg_mul, neg_div, mul_div_cancel_left₀ _ h]; ring

end WikiPhysics.AbrahamLorentzForce
