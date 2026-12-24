import WikiPhysics.Basic

/-!
# Apparent horizon — zero expansion at r = 2M, Geroch's galaxy, and a horizon-scale observation

* Experimental axiom: Event Horizon Telescope (2022), ring diameter of Sgr A*, 51.8 ± 2.3 µas.
* within_error_bar: the general-relativistic shadow of a Schwarzschild black hole,
  2√27 GM/(c²D), with M = 4.152 × 10⁶ M_⊙ and D = 8.178 kpc (GRAVITY 2019; their uncertainties
  are not propagated here), is ≈ 52.08 µas, inside the bar. Exclusion: with no light bending the
  black disc would be only the horizon diameter 2R_s/D ≈ 20.0 µas, outside. This tests the size
  of the photon ring/shadow, a horizon-scale prediction; it does not observe the apparent horizon
  itself (which is slicing-dependent).
* Theory (algebra): outgoing null expansion in Schwarzschild ∝ (1 − 2M/r), zero at r = 2M,
  negative inside; Geroch's example: 10¹¹ solar masses have R_s ≈ 2.95 × 10¹⁴ m; packed inside it
  the mean spacing ≈ 10¹¹ m is still ≫ the solar radius 7 × 10⁸ m.
-/

namespace WikiPhysics.ApparentHorizon

def ehtSgrA : Bar := ⟨51.8 - 2.3, 51.8 + 2.3⟩

axiom ringSgrA : ℝ
axiom ringSgrA_measured : ehtSgrA.mem ringSgrA

/-- θ_g = GM/(c²D) in µas with the quoted numbers: 5.0113 (pure arithmetic). -/
theorem theta_g :
    (5.011 : ℝ) ≤ 1.32712440018e20 * 4.152e6 / (299792458^2 * (8.178 * 3.0857e19)) * 206264.806e6 ∧
    1.32712440018e20 * 4.152e6 / (299792458^2 * (8.178 * 3.0857e19)) * 206264.806e6 ≤ (5.012 : ℝ) := by
  constructor <;> norm_num

theorem sqrt27_bounds : (5.196 : ℝ) ≤ Real.sqrt 27 ∧ Real.sqrt 27 ≤ 5.197 := by
  constructor
  · rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  · rw [Real.sqrt_le_left (by norm_num)]; norm_num

/-- 2√27 θ_g ∈ [2·5.196·5.011, 2·5.197·5.012] ⊂ bar. -/
theorem within_error_bar (s t : ℝ) (hs : 5.196 ≤ s ∧ s ≤ 5.197) (ht : 5.011 ≤ t ∧ t ≤ 5.012) :
    ehtSgrA.mem (2 * s * t) := by
  obtain ⟨h1, h2⟩ := hs
  obtain ⟨h3, h4⟩ := ht
  constructor
  · show (51.8 - 2.3 : ℝ) ≤ 2 * s * t; nlinarith
  · show 2 * s * t ≤ (51.8 + 2.3 : ℝ); nlinarith

theorem no_lensing_excluded (t : ℝ) (ht : 5.011 ≤ t ∧ t ≤ 5.012) : ¬ ehtSgrA.mem (4 * t) := by
  rintro ⟨h, _⟩
  have h' : (51.8 - 2.3 : ℝ) ≤ 4 * t := h
  linarith [ht.2]

/-- Outgoing expansion factor 1 − 2M/r vanishes at r = 2M and is negative for 0 < r < 2M. -/
theorem expansion_zero (M : ℝ) (hM : M ≠ 0) : 1 - 2 * M / (2 * M) = 0 := by
  rw [div_self (mul_ne_zero two_ne_zero hM)]; ring

theorem expansion_negative (M r : ℝ) (hr : 0 < r) (h : r < 2 * M) : 1 - 2 * M / r < 0 := by
  rw [sub_neg, lt_div_iff₀ hr]; linarith

/-- Geroch: R_s of 10¹¹ suns is 2.95e14 m; spacing (4/3 π R³/N)^(1/3) ≈ 1.0e11 m: check cube. -/
theorem geroch : (1.0e11 : ℝ)^3 < 4 / 3 * 3.15 * (2.95e14)^3 / 1e11 ∧
    4 / 3 * 3.14 * (2.95e14)^3 / 1e11 < (1.1e11 : ℝ)^3 ∧ (7e8 : ℝ) * 100 < 1.0e11 := by
  norm_num

end WikiPhysics.ApparentHorizon
