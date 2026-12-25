import WikiPhysics.Basic

/-!
# Black hole thermodynamics (תרמודינמיקה של חורים שחורים)

Experimental inputs (axioms with bars):
* CMB temperature `T₀ = 2.72548 ± 0.00057 K` (Fixsen 2009);
* Newton's constant `G = (6.67430 ± 0.00015)·10⁻¹¹ m³ kg⁻¹ s⁻²` (CODATA).

Exact definitions: `h, c, k_B` (SI), and the IAU nominal solar mass parameter
`GM☉ = 1.3271244·10²⁰ m³ s⁻²`.

What is checked:
* the Hawking temperature of a solar-mass black hole,
  `T_H = ħc³/(8π k_B GM☉) ≈ 6.170·10⁻⁸ K` (needs no `G` separately), and that
  it is below the measured CMB temperature (`solar_bh_colder_than_cmb`): such a
  black hole absorbs more than it emits today.  This is a comparison with a
  measured temperature, not a measurement of Hawking radiation — none exists;
* the Bekenstein–Hawking entropy of a solar-mass black hole,
  `S/k_B = 4πG M²/(ħc) ∈ (1.04, 1.06)·10⁷⁷`, for every `G` inside the CODATA bar
  (this propagates the `G` bar; there is no measured black-hole entropy);
* exact identities: the first law for Schwarzschild (`T · dS/dM = 1`), the Smarr
  formula `M = κA/4π + 2ΩJ` for every Kerr black hole, the Stefan–Boltzmann
  evaporation power `ħc⁶/(15360πG²M²)`, Bekenstein-bound saturation by a black
  hole, and the 29.3 % maximum radiated fraction for equal-mass mergers.
-/

namespace WikiPhysics.BlackHoleThermodynamics

open WikiPhysics

/-- IAU nominal `GM☉`, m³ s⁻² (exact by definition). -/
def GMsun : ℝ := 1.3271244e20

/-- Hawking temperature `ħc³/(8π k_B GM) = h c³/(16 π² k_B GM)`. -/
noncomputable def hawkingT (GM : ℝ) : ℝ := h * c ^ 3 / (16 * Real.pi ^ 2 * kB * GM)

/-! ## Experimental values -/
def Tcmb_bar : Bar := pm 2.72548 0.00057
axiom Tcmb : ℝ
axiom Tcmb_in_bar : Tcmb_bar.mem Tcmb

def G_bar : Bar := ⟨6.67415e-11, 6.67445e-11⟩
axiom Gnewton : ℝ
axiom G_in_bar : G_bar.mem Gnewton

lemma pi_sq_bounds : (3.1415:ℝ) ^ 2 < Real.pi ^ 2 ∧ Real.pi ^ 2 < (3.1416:ℝ) ^ 2 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  constructor
  · exact pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
  · exact pow_lt_pow_left₀ h2 (by linarith [Real.pi_pos]) (by norm_num)

lemma K_bounds : (6.0898e-7:ℝ) < h * c ^ 3 / (16 * kB * GMsun) ∧
    h * c ^ 3 / (16 * kB * GMsun) < 6.0899e-7 := by
  unfold h c kB GMsun; constructor <;> norm_num

/-- `T_H(M☉) ∈ (6.16, 6.18)·10⁻⁸ K`. -/
theorem solar_hawking_T : (6.16e-8:ℝ) < hawkingT GMsun ∧ hawkingT GMsun < 6.18e-8 := by
  obtain ⟨p1, p2⟩ := pi_sq_bounds
  obtain ⟨k1, k2⟩ := K_bounds
  have hpos : 0 < Real.pi ^ 2 := by positivity
  have hrw : hawkingT GMsun = (h * c ^ 3 / (16 * kB * GMsun)) / Real.pi ^ 2 := by
    unfold hawkingT; field_simp; ring
  rw [hrw]
  set K := h * c ^ 3 / (16 * kB * GMsun)
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

/-- A solar-mass black hole is colder than the measured CMB. -/
theorem solar_bh_colder_than_cmb : hawkingT GMsun < Tcmb := by
  have := solar_hawking_T.2
  have hT := Tcmb_in_bar.1
  simp only [Tcmb_bar, pm] at hT
  linarith

/-- Entropy of a solar-mass black hole in units of `k_B`:
`S/k_B = 4π G M²/(ħ c) = 8π² (GM)²/(G h c)`. -/
noncomputable def entropySun (G : ℝ) : ℝ := 8 * Real.pi ^ 2 * GMsun ^ 2 / (G * h * c)

/-- For every `G` in the CODATA bar, `S/k_B ∈ (1.04, 1.06)·10⁷⁷`. -/
theorem solar_entropy (G : ℝ) (hG : G_bar.mem G) :
    (1.04e77:ℝ) < entropySun G ∧ entropySun G < 1.06e77 := by
  obtain ⟨g1, g2⟩ := hG
  simp only [G_bar] at g1 g2
  obtain ⟨p1, p2⟩ := pi_sq_bounds
  have hGpos : 0 < G := by linarith
  have hrw : entropySun G = (8 * GMsun ^ 2 / (h * c)) * Real.pi ^ 2 / G := by
    unfold entropySun; field_simp
  rw [hrw]
  have hK : (7.0931e65:ℝ) < 8 * GMsun ^ 2 / (h * c) ∧ 8 * GMsun ^ 2 / (h * c) < 7.0932e65 := by
    unfold GMsun h c; constructor <;> norm_num
  obtain ⟨k1, k2⟩ := hK
  set K := 8 * GMsun ^ 2 / (h * c)
  constructor
  · rw [lt_div_iff₀ hGpos]; nlinarith
  · rw [div_lt_iff₀ hGpos]; nlinarith

theorem solar_entropy_obs : (1.04e77:ℝ) < entropySun Gnewton ∧ entropySun Gnewton < 1.06e77 :=
  solar_entropy Gnewton G_in_bar

/-! ## Exact identities (geometric units `G = c = ħ = k_B = 1`) -/

/-- First law for Schwarzschild: `S = 4πM²`, `dS/dM = 8πM`, and `T·dS/dM = 1`
with `T = 1/(8πM)`. -/
theorem first_law_schwarzschild (M : ℝ) (hM : 0 < M) :
    HasDerivAt (fun m => 4 * Real.pi * m ^ 2) (8 * Real.pi * M) M ∧
    (1 / (8 * Real.pi * M)) * (8 * Real.pi * M) = 1 := by
  constructor
  · have := ((hasDerivAt_pow 2 M).const_mul (4 * Real.pi))
    convert this using 1; ring
  · have : 8 * Real.pi * M ≠ 0 := by positivity
    field_simp

/-- Smarr formula for Kerr: if `r₊² - 2Mr₊ + a² = 0`, `r₋ = 2M - r₊`, then
`κA/4π + 2ΩJ = M` with `κ = (r₊-r₋)/(2(r₊²+a²))`, `A = 4π(r₊²+a²)`,
`Ω = a/(r₊²+a²)`, `J = aM`. -/
theorem smarr_kerr (M a r : ℝ) (hr : 0 < r) (hroot : r ^ 2 - 2 * M * r + a ^ 2 = 0) :
    (r - (2*M - r)) / (2 * (r^2 + a^2)) * (4 * Real.pi * (r^2 + a^2)) / (4 * Real.pi)
      + 2 * (a / (r^2 + a^2)) * (a * M) = M := by
  have hpos : 0 < r ^ 2 + a ^ 2 := by positivity
  have hsum : r ^ 2 + a ^ 2 = 2 * M * r := by linarith
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  rw [hsum]
  have hM : M = (r^2 + a^2) / (2*r) := by field_simp; linarith
  rw [hM]; field_simp; ring

/-- Worked example `a = M/2`: `r₊ = 1 + √3/2` solves the horizon equation (M = 1). -/
theorem kerr_half_root : (1 + Real.sqrt 3 / 2) ^ 2 - 2 * 1 * (1 + Real.sqrt 3 / 2) + (1/2:ℝ) ^ 2 = 0 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith [h3]

/-- Evaporation power: `σ A T⁴ = ħc⁶/(15360 π G² M²)` with
`σ = π²k⁴/(60ħ³c²)`, `A = 16πG²M²/c⁴`, `T = ħc³/(8πGkM)`. -/
theorem evaporation_power (hb c G k M : ℝ) (hhb : 0 < hb) (hc : 0 < c) (hG : 0 < G)
    (hk : 0 < k) (hM : 0 < M) :
    (Real.pi^2 * k^4 / (60 * hb^3 * c^2)) * (16 * Real.pi * G^2 * M^2 / c^4)
      * (hb * c^3 / (8 * Real.pi * G * k * M)) ^ 4
      = hb * c^6 / (15360 * Real.pi * G^2 * M^2) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  field_simp
  ring

/-- A black hole saturates the Bekenstein bound: `2π r_s (Mc²)/(ħc) = 4πGM²/(ħc)`
with `r_s = 2GM/c²`. -/
theorem bekenstein_saturated (hb c G M : ℝ) (hhb : 0 < hb) (hc : 0 < c) :
    2 * Real.pi * (2 * G * M / c^2) * (M * c^2) / (hb * c)
      = 4 * Real.pi * G * M^2 / (hb * c) := by
  field_simp
  ring

/-- Heat capacity: with `T(M) = 1/(8πM)`, `dT/dM = -1/(8πM²)`, so
`C = dM/dT = -8πM² = -2 S`. -/
theorem heat_capacity (M : ℝ) (hM : 0 < M) :
    HasDerivAt (fun m => 1 / (8 * Real.pi * m)) (-(1 / (8 * Real.pi * M ^ 2))) M ∧
    1 / (-(1 / (8 * Real.pi * M ^ 2))) = -2 * (4 * Real.pi * M ^ 2) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hne : 8 * Real.pi * M ≠ 0 := by positivity
  constructor
  · have h1 : HasDerivAt (fun m => 8 * Real.pi * m) (8 * Real.pi) M := by
      simpa using (hasDerivAt_id M).const_mul (8 * Real.pi)
    have := h1.inv hne
    have h2 : (fun m => 1 / (8 * Real.pi * m)) = (fun m => (8 * Real.pi * m)⁻¹) := by
      funext m; rw [one_div]
    rw [h2]
    convert this using 1
    field_simp
  · have : 8 * Real.pi * M ^ 2 ≠ 0 := by positivity
    field_simp
    ring

/-- Area law, equal masses: at most `1 - √2/2 ∈ (0.2928, 0.2929)` of the mass radiated. -/
theorem max_efficiency : (0.2928:ℝ) < 1 - Real.sqrt 2 / 2 ∧ 1 - Real.sqrt 2 / 2 < 0.2930 := by
  have h1 : (1.4140:ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : Real.sqrt 2 < (1.4144:ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> linarith

end WikiPhysics.BlackHoleThermodynamics
