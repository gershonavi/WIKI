import Mathlib
import WikiPhysics.Basic

/-!
# Crystal momentum (quasi-wave vector) (תנע גבישי)

**No experimental axiom.** Crystal momentum is a label of the eigenstates of the lattice
translation operator; the article quotes no measured value that a theorem here could
reproduce. What is proved is the exact mathematics behind the article's worked examples:

* `band_periodic`: the tight-binding band `E(k) = −2t cos(ka)` is unchanged by
  `k ↦ k + 2π/a` (crystal momentum is defined only modulo a reciprocal-lattice vector);
* `bvk_quantisation`: with Born–von Kármán conditions on `N` cells, `k = 2πn/(Na)` gives
  `e^{ikNa} = 1` in the real form `cos(kNa) = 1`;
* `band_velocity`: `dE/dk = 2ta sin(ka)` (so the group velocity is `(1/ħ) dE/dk`);
* `bloch_periodic`: along the semiclassical trajectory `k(t) = k₀ + Ft/ħ` the band energy is
  periodic with the Bloch period `T_B = 2πħ/(Fa)`;
* `phonon_periodic`: the monatomic-chain phonon dispersion `ω = 2ω₀|sin(qa/2)|` is also
  periodic with period `2π/a`;
* `folding`, `umklapp_example`: the folding arithmetic of the 1D examples;
* `bloch_period_number`: `T_B = h/(eEa)` for `E = 10⁶ V/m`, `a = 10 nm` lies between
  4.13e-13 s and 4.14e-13 s (exact SI `h`, `e`);
* `photon_ratio`: a 500 nm photon has a wave number 0.002 of the zone-boundary value `π/a`
  for `a = 0.5 nm`.
-/

namespace WikiPhysics.CrystalMomentum

open WikiPhysics Real

noncomputable section

/-- Tight-binding band. -/
def band (t a k : ℝ) : ℝ := -2 * t * Real.cos (k * a)

theorem band_periodic (t a k : ℝ) (ha : a ≠ 0) :
    band t a (k + 2 * π / a) = band t a k := by
  unfold band
  have hk : (k + 2 * π / a) * a = k * a + 2 * π := by
    first | (field_simp; ring) | field_simp | (rw [add_mul, div_mul_cancel₀ _ ha])
  rw [hk, Real.cos_add_two_pi]

theorem bvk_quantisation (a : ℝ) (N : ℕ) (n : ℤ) (ha : a ≠ 0) (hN : (N : ℝ) ≠ 0) :
    Real.cos (2 * π * n / (N * a) * (N * a)) = 1 := by
  have hk : 2 * π * n / (N * a) * (N * a) = (n : ℝ) * (2 * π) := by
    first | (field_simp; ring) | field_simp | ring
  rw [hk, Real.cos_int_mul_two_pi]

theorem band_velocity (t a k : ℝ) :
    HasDerivAt (fun y => band t a y) (2 * t * a * Real.sin (k * a)) k := by
  have h1 : HasDerivAt (fun y : ℝ => y * a) a k := by
    simpa using (hasDerivAt_id k).mul_const a
  have h2 := (h1.cos).const_mul (-2 * t)
  unfold band
  convert h2 using 1
  ring

theorem bloch_periodic (t0 a k0 F hb s : ℝ) (ha : a ≠ 0) (hF : F ≠ 0) (hh : hb ≠ 0) :
    band t0 a (k0 + F * (s + 2 * π * hb / (F * a)) / hb) = band t0 a (k0 + F * s / hb) := by
  have hk : k0 + F * (s + 2 * π * hb / (F * a)) / hb = (k0 + F * s / hb) + 2 * π / a := by
    first | (field_simp; ring) | field_simp | ring
  rw [hk, band_periodic _ _ _ ha]

/-- Monatomic chain phonon dispersion. -/
def omega (w0 a q : ℝ) : ℝ := 2 * w0 * |Real.sin (q * a / 2)|

theorem phonon_periodic (w0 a q : ℝ) (ha : a ≠ 0) :
    omega w0 a (q + 2 * π / a) = omega w0 a q := by
  unfold omega
  have hq : (q + 2 * π / a) * a / 2 = q * a / 2 + π := by
    first | (field_simp; ring) | field_simp | ring
  rw [hq, Real.sin_add_pi, abs_neg]

/-- Folding `k = 1.3 π/a` into the first zone gives `−0.7 π/a`. -/
theorem folding (a : ℝ) : 1.3 * π / a - 2 * π / a = -0.7 * π / a := by ring

/-- Two phonons `0.6 π/a` add to `1.2 π/a`, folded to `−0.8 π/a` (umklapp, `G = 2π/a`). -/
theorem umklapp_example (a : ℝ) :
    0.6 * π / a + 0.6 * π / a - 2 * π / a = -0.8 * π / a := by ring

theorem bloch_period_number :
    4.13e-13 < h / (e * 1e6 * 1e-8) ∧ h / (e * 1e6 * 1e-8) < 4.14e-13 := by
  unfold h e
  constructor <;> norm_num

theorem photon_ratio : (2 * π / 500e-9) / (π / 0.5e-9) = 0.002 := by
  have hp : π ≠ 0 := Real.pi_ne_zero
  first | (field_simp; norm_num) | field_simp | (rw [div_div_div_cancel_right₀ hp]; norm_num)

end

end WikiPhysics.CrystalMomentum
