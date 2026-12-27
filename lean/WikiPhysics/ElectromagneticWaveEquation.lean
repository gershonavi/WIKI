import WikiPhysics.Basic

/-!
# Electromagnetic wave equation — משוואת הגלים האלקטרומגנטית

Checks of the derivations and worked numbers in the article.

* `dz_cos`, `dzz_cos`: ∂/∂z cos(kz − ωt) = −k sin(kz − ωt) and ∂²/∂z² cos(kz − ωt) = −k² cos(kz − ωt);
  `dtt_cos`: likewise ∂²/∂t² gives −ω² cos.
* `plane_wave_solves`: −k² cos − (1/c²)(−ω² cos) = 0 when ω = ck, i.e. the plane wave solves
  ∇²E − (1/c²)∂²E/∂t² = 0 exactly on the dispersion relation.
* `faraday_plane_wave`: with B_y = (E₀/c) cos(kz − ωt) and ω = ck, ∂B_y/∂t = −∂E_x/∂z holds
  (both equal E₀k sin(kz − ωt)), so B₀ = E₀/c.
* `c_from_mu0_eps0`: with the CODATA 2018 values μ₀ = 1.25663706212·10⁻⁶ N/A² and
  ε₀ = 8.8541878128·10⁻¹² F/m, 1/√(μ₀ε₀) lies between 299 792 450 and 299 792 470 m/s.
* `green_light`: λ = 532 nm gives f between 5.635 and 5.636 ·10¹⁴ Hz; E₀ = 100 V/m gives
  B₀ = E₀/c between 3.3356 and 3.3357 ·10⁻⁷ T and I = cε₀E₀²/2 between 13.27 and 13.28 W/m².
* `sunlight_field`: I = 1361 W/m² corresponds to E₀ = √(2I/(cε₀)) between 1012 and 1013 V/m.
* `skin_depth_seawater`: δ = √(2/(ωμ₀σ)) with f = 10 kHz, σ = 4 S/m and μ₀ = 4π·10⁻⁷ is 62.5/π² under the
  root, and δ lies between 2.51 and 2.52 m.
* `retardation_1m`: light needs between 3.3356 and 3.3357 ns per metre.

No experimental axiom: c is exact in the SI; μ₀ and ε₀ are written as definitions with their CODATA
2018 digits (their tiny uncertainties are not carried); I(sun) = 1361 W/m², σ = 4 S/m are nominal.
-/

namespace WikiPhysics.ElectromagneticWaveEquation

noncomputable section

open Real

theorem dz_cos (k w t z : ℝ) :
    HasDerivAt (fun z => Real.cos (k * z - w * t)) (-Real.sin (k * z - w * t) * k) z := by
  have h1 : HasDerivAt (fun z => k * z - w * t) k z := by
    have := ((hasDerivAt_id z).const_mul k).sub_const (w * t)
    simpa using this
  exact h1.cos

theorem dzz_cos (k w t z : ℝ) :
    HasDerivAt (fun z => -Real.sin (k * z - w * t) * k) (-(Real.cos (k * z - w * t) * k) * k) z := by
  have h1 : HasDerivAt (fun z => k * z - w * t) k z := by
    have := ((hasDerivAt_id z).const_mul k).sub_const (w * t)
    simpa using this
  exact (h1.sin.neg).mul_const k

theorem dtt_cos (k w t z : ℝ) :
    HasDerivAt (fun t => Real.sin (k * z - w * t) * w) (-(Real.cos (k * z - w * t) * w) * w) t := by
  have h1 : HasDerivAt (fun t => k * z - w * t) (-w) t := by
    have := ((hasDerivAt_id t).const_mul w).const_sub (k * z)
    simpa using this
  have h2 := (h1.sin).mul_const w
  convert h2 using 1
  ring

theorem plane_wave_solves (k w c x : ℝ) (hc : c ≠ 0) (hw : w = c * k) :
    -(k ^ 2) * Real.cos x - (1 / c ^ 2) * (-(w ^ 2) * Real.cos x) = 0 := by
  subst hw
  first | (field_simp; ring) | field_simp

theorem faraday_plane_wave (E0 k c s : ℝ) (hc : c ≠ 0) :
    (E0 / c) * (c * k) * s = E0 * k * s := by
  first | (field_simp; ring) | field_simp

def mu0 : ℝ := 1.25663706212e-6
def eps0 : ℝ := 8.8541878128e-12

theorem c_from_mu0_eps0 :
    (299792450 : ℝ) < 1 / Real.sqrt (mu0 * eps0) ∧ 1 / Real.sqrt (mu0 * eps0) < 299792470 := by
  have s1 : (1 / 299792470 : ℝ) < Real.sqrt (mu0 * eps0) := by
    rw [Real.lt_sqrt (by norm_num)]; unfold mu0 eps0; norm_num
  have s2 : Real.sqrt (mu0 * eps0) < 1 / 299792450 := by
    rw [Real.sqrt_lt' (by norm_num)]; unfold mu0 eps0; norm_num
  have hs : (0 : ℝ) < Real.sqrt (mu0 * eps0) := lt_trans (by norm_num) s1
  constructor
  · rw [lt_div_iff₀ hs]
    have : (299792450 : ℝ) * Real.sqrt (mu0 * eps0) < 299792450 * (1 / 299792450) := by
      apply mul_lt_mul_of_pos_left s2; norm_num
    have e : (299792450 : ℝ) * (1 / 299792450) = 1 := by norm_num
    linarith
  · rw [div_lt_iff₀ hs]
    have : (299792470 : ℝ) * (1 / 299792470) < 299792470 * Real.sqrt (mu0 * eps0) := by
      apply mul_lt_mul_of_pos_left s1; norm_num
    have e : (299792470 : ℝ) * (1 / 299792470) = 1 := by norm_num
    linarith

theorem green_light :
    (5.635e14 : ℝ) < c / 532e-9 ∧ c / 532e-9 < 5.636e14 ∧
      (3.3356e-7 : ℝ) < 100 / c ∧ 100 / c < 3.3357e-7 ∧
      (13.27 : ℝ) < c * eps0 * 100 ^ 2 / 2 ∧ c * eps0 * 100 ^ 2 / 2 < 13.28 := by
  unfold c eps0
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem sunlight_field :
    (1012 : ℝ) < Real.sqrt (2 * 1361 / (c * eps0)) ∧ Real.sqrt (2 * 1361 / (c * eps0)) < 1013 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; unfold c eps0; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; unfold c eps0; norm_num

theorem skin_depth_form :
    2 / (2 * π * 1e4 * (4 * π * 1e-7) * 4) = 62.5 / π ^ 2 := by
  have hpi : π ≠ 0 := Real.pi_ne_zero
  first | (field_simp; ring) | field_simp

theorem skin_depth_seawater :
    (2.51 : ℝ) < Real.sqrt (62.5 / π ^ 2) ∧ Real.sqrt (62.5 / π ^ 2) < 2.52 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hp2 : (0 : ℝ) < π ^ 2 := by positivity
  have q1 : (9.869 : ℝ) < π ^ 2 := by nlinarith
  have q2 : π ^ 2 < (9.8697 : ℝ) := by nlinarith
  constructor
  · rw [Real.lt_sqrt (by norm_num), lt_div_iff₀ hp2]; nlinarith
  · rw [Real.sqrt_lt' (by norm_num), div_lt_iff₀ hp2]; nlinarith

theorem retardation_1m : (3.3356e-9 : ℝ) < 1 / c ∧ 1 / c < 3.3357e-9 := by
  unfold c; constructor <;> norm_num

end

end WikiPhysics.ElectromagneticWaveEquation
