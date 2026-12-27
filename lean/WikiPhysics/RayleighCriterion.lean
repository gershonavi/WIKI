import WikiPhysics.Basic

/-!
# Rayleigh criterion (קריטריון ריילי)

Checks of the derivations and worked numbers in the article.

Exact statements:
* `slit_zero`, `slit_midpoint`: `sin β` vanishes at `β = π` and `(sin β/β)² = 4/π²` at `β = π/2`;
  `slit_dip`: `8/π² ∈ (0.810, 0.811)`, a 19% dip;
* `microscope`: `2 n d sin α = 1.22 λ` gives `d = 0.61 λ/(n sin α)`;
* `grating`: `m N (λ + Δλ) = m N λ + λ` iff `λ = m N Δλ`;
* `ring_exchange`: energy released when two rings of a rotating fluid are exchanged, and
  `rayleigh_unstable`: it is negative iff `L₂² < L₁²`;
* `roughness`: phase `4π h cos θ/λ < π/2` iff `h < λ/(8 cos θ)`.

The factor 1.22: `airyPoly` is the power series of `2 J₁(v)/v` cut after `z⁷`, with `z = v²/4`.
`airy_sign_change` proves that it is positive at `v = 3.8315` and negative at `v = 3.8319`.
The bound on the neglected tail and the identification with the Bessel function are **not** formalised.

Numbers: the eye, the 20 cm telescope, Hubble, the 39 m telescope, the 30 m dish, the microscope,
sodium lines, Dawes' limit in radians.

Experiment (one axiom):
* `ring_M87` with `ring_M87_bar`: diameter of the ring of M87*, 42 ± 3 microarcseconds
  (published bar, EHT Collaboration 2019, quoted from memory).
* `eht_resolves`: `λ/B` for 1.3 mm and 10 700 km is below the measured diameter;
  `dish_does_not`: the Rayleigh angle of a single 30 m dish is more than 200 000 times larger than it.

The criterion itself is a convention, so there is nothing to test experimentally in the 26% rule.
-/

namespace WikiPhysics.RayleighCriterion

noncomputable section

lemma pi_sq_bounds : 9.869 < Real.pi ^ 2 ∧ Real.pi ^ 2 < 9.870 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  constructor <;> nlinarith

/-! ## Slit -/

theorem slit_zero : Real.sin Real.pi / Real.pi = 0 := by simp

theorem slit_midpoint : (Real.sin (Real.pi / 2) / (Real.pi / 2)) ^ 2 = 4 / Real.pi ^ 2 := by
  rw [Real.sin_pi_div_two]
  have := Real.pi_pos.ne'
  field_simp
  norm_num

theorem slit_dip : 0.810 < 8 / Real.pi ^ 2 ∧ 8 / Real.pi ^ 2 < 0.811 := by
  obtain ⟨p1, p2⟩ := pi_sq_bounds
  have hp : 0 < Real.pi ^ 2 := by positivity
  constructor
  · rw [lt_div_iff₀ hp]; linarith
  · rw [div_lt_iff₀ hp]; linarith

/-! ## Circular aperture -/

/-- Series of `2 J₁(v)/v` up to `z⁷`, `z = v²/4`. -/
def airyPoly (z : ℝ) : ℝ :=
  1 - z / 2 + z ^ 2 / 12 - z ^ 3 / 144 + z ^ 4 / 2880 - z ^ 5 / 86400 + z ^ 6 / 3628800
    - z ^ 7 / 203212800

theorem airy_sign_change : 0 < airyPoly (3.8315 ^ 2 / 4) ∧ airyPoly (3.8319 ^ 2 / 4) < 0 := by
  unfold airyPoly
  constructor <;> norm_num

theorem factor_122 : 1.219 < 3.8317 / Real.pi ∧ 3.8317 / Real.pi < 1.220 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  constructor
  · rw [lt_div_iff₀ Real.pi_pos]; linarith
  · rw [div_lt_iff₀ Real.pi_pos]; linarith

/-- Amplitude half way between two sources at the Rayleigh distance, `v = 3.8317/2`. -/
theorem midpoint_amplitude : 0.606 < airyPoly ((3.8317 / 2) ^ 2 / 4) ∧
    airyPoly ((3.8317 / 2) ^ 2 / 4) < 0.607 := by
  unfold airyPoly
  constructor <;> norm_num

theorem incoherent_dip : (0.734 : ℝ) < 2 * 0.606 ^ 2 ∧ (2 * 0.607 ^ 2 : ℝ) < 0.737 := by norm_num
theorem coherent_peak : (1.46 : ℝ) < (0.606 + 0.606) ^ 2 := by norm_num

/-! ## Instruments (angles in arcseconds) -/

def arcsec (lam D : ℝ) : ℝ := 1.22 * lam / D * (180 * 3600 / Real.pi)

lemma arcsec_bounds (lam D lo hi : ℝ) (hD : 0 < D) (hl : 0 < lam)
    (h1 : lo * D * 3.1416 < 1.22 * lam * 648000) (h2 : 1.22 * lam * 648000 < hi * D * 3.1415)
    (hlo : 0 < lo) (hhi : 0 < hi) : lo < arcsec lam D ∧ arcsec lam D < hi := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have e : arcsec lam D = 1.22 * lam * 648000 / (D * Real.pi) := by
    unfold arcsec
    have := Real.pi_pos.ne'
    have := hD.ne'
    field_simp
    ring
  have hp : 0 < D * Real.pi := mul_pos hD Real.pi_pos
  rw [e]
  constructor
  · rw [lt_div_iff₀ hp]
    have : lo * D * Real.pi < lo * D * 3.1416 := by
      apply mul_lt_mul_of_pos_left p2; positivity
    linarith [mul_assoc lo D Real.pi]
  · rw [div_lt_iff₀ hp]
    have : hi * D * 3.1415 < hi * D * Real.pi := by
      apply mul_lt_mul_of_pos_left p1; positivity
    linarith [mul_assoc hi D Real.pi]

theorem eye : 46 < arcsec 550e-9 3e-3 ∧ arcsec 550e-9 3e-3 < 46.3 := by
  apply arcsec_bounds <;> norm_num
theorem amateur : 0.69 < arcsec 550e-9 0.2 ∧ arcsec 550e-9 0.2 < 0.70 := by
  apply arcsec_bounds <;> norm_num
theorem hubble : 0.052 < arcsec 500e-9 2.4 ∧ arcsec 500e-9 2.4 < 0.053 := by
  apply arcsec_bounds <;> norm_num
theorem elt : 0.0141 < arcsec 2.2e-6 39 ∧ arcsec 2.2e-6 39 < 0.0143 := by
  apply arcsec_bounds <;> norm_num
theorem dish30 : 10.8 < arcsec 1.3e-3 30 ∧ arcsec 1.3e-3 30 < 11 := by
  apply arcsec_bounds <;> norm_num

theorem headlights : 6700 < 1.5 / (1.22 * 550e-9 / 3e-3 : ℝ) ∧ 1.5 / (1.22 * 550e-9 / 3e-3 : ℝ) < 6710 := by
  norm_num
theorem moon : 1289 < (1.22 * 550e-9 / 0.2 * 3.844e8 : ℝ) ∧ (1.22 * 550e-9 / 0.2 * 3.844e8 : ℝ) < 1290 := by
  norm_num
theorem oil_objective : 239 < (0.61 * 550 / 1.4 : ℝ) ∧ (0.61 * 550 / 1.4 : ℝ) < 240 := by norm_num
theorem sodium : 986 < (589.3 / 0.597 : ℝ) ∧ (589.3 / 0.597 : ℝ) < 988 := by norm_num

/-- Dawes: 4.56 arcseconds times one inch is a length of about 562 nm. -/
theorem dawes : 5.61e-7 < 4.56 * (Real.pi / 648000) * 0.0254 ∧
    4.56 * (Real.pi / 648000) * 0.0254 < 5.62e-7 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  constructor <;> norm_num <;> linarith

/-! ## Microscope and grating -/

theorem microscope (n d s lam : ℝ) (hn : 0 < n) (hs : 0 < s) (h : 2 * n * d * s = 1.22 * lam) :
    d = 0.61 * lam / (n * s) := by
  rw [eq_div_iff (mul_pos hn hs).ne']
  linarith

theorem grating (m N lam dl : ℝ) : m * N * (lam + dl) = m * N * lam + lam ↔ lam = m * N * dl := by
  constructor <;> intro h <;> linarith

/-! ## Rotating fluid -/

theorem ring_exchange (L1 L2 r1 r2 : ℝ) :
    1 / 2 * (L2 ^ 2 / r1 ^ 2 + L1 ^ 2 / r2 ^ 2) - 1 / 2 * (L1 ^ 2 / r1 ^ 2 + L2 ^ 2 / r2 ^ 2)
      = 1 / 2 * (L2 ^ 2 - L1 ^ 2) * (1 / r1 ^ 2 - 1 / r2 ^ 2) := by ring

theorem rayleigh_unstable (L1 L2 r1 r2 : ℝ) (h1 : 0 < r1) (h12 : r1 < r2) :
    1 / 2 * (L2 ^ 2 - L1 ^ 2) * (1 / r1 ^ 2 - 1 / r2 ^ 2) < 0 ↔ L2 ^ 2 < L1 ^ 2 := by
  have hsq : r1 ^ 2 < r2 ^ 2 := pow_lt_pow_left₀ h12 h1.le two_ne_zero
  have hpos : 0 < 1 / r1 ^ 2 - 1 / r2 ^ 2 := by
    have := one_div_lt_one_div_of_lt (by positivity : 0 < r1 ^ 2) hsq
    linarith
  constructor
  · intro h
    by_contra hn
    push_neg at hn
    have : 0 ≤ 1 / 2 * (L2 ^ 2 - L1 ^ 2) * (1 / r1 ^ 2 - 1 / r2 ^ 2) :=
      mul_nonneg (by linarith) hpos.le
    linarith
  · intro h
    exact mul_neg_of_neg_of_pos (by linarith) hpos

theorem roughness (hh lam cs : ℝ) (hl : 0 < lam) (hc : 0 < cs) :
    4 * Real.pi * hh * cs / lam < Real.pi / 2 ↔ hh < lam / (8 * cs) := by
  have hp := Real.pi_pos
  rw [div_lt_iff₀ hl, lt_div_iff₀ (by positivity : 0 < 8 * cs)]
  constructor
  · intro h
    by_contra hn
    push_neg at hn
    have := mul_le_mul_of_nonneg_left hn hp.le
    linarith
  · intro h
    have := mul_lt_mul_of_pos_left h hp
    linarith

/-! ## Event Horizon Telescope -/

/-- Diameter of the ring of M87*, microarcseconds. -/
axiom ring_M87 : ℝ
axiom ring_M87_bar : (pm 42 3).mem ring_M87

/-- `λ/B` in microarcseconds. -/
def ehtBeam : ℝ := 1.3e-3 / 1.07e7 * (648000 / Real.pi) * 1e6

theorem eht_beam_value : 25 < ehtBeam ∧ ehtBeam < 25.1 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have e : ehtBeam = 1.3e-3 / 1.07e7 * 648000 * 1e6 / Real.pi := by unfold ehtBeam; ring
  rw [e]
  constructor
  · rw [lt_div_iff₀ Real.pi_pos]; norm_num; linarith
  · rw [div_lt_iff₀ Real.pi_pos]; norm_num; linarith

theorem eht_resolves : ehtBeam < ring_M87 := by
  have h1 := eht_beam_value.2
  have h2 : (42 : ℝ) - 3 ≤ ring_M87 := ring_M87_bar.1
  linarith

theorem dish_does_not : 200000 * ring_M87 < arcsec 1.3e-3 30 * 1e6 := by
  have h1 := dish30.1
  have h2 : ring_M87 ≤ (42 : ℝ) + 3 := ring_M87_bar.2
  linarith

end

end WikiPhysics.RayleighCriterion
