import WikiPhysics.Basic

/-!
# Wien approximation — the Wien tail of the CMB

* Experimental axiom: COBE-FIRAS residual from a 2.728 K blackbody at 19.06 cm⁻¹: −6 ± 35 kJy/sr
  (Fixsen et al., ApJ 473, 576 (1996), Table 4).
* Theory: the Wien approximation differs from Planck by −B_P e^{−x}; at x = 10.05 this is −0.51 kJy/sr —
  inside (we carry B_P e^{−x} as a parameter between 0.50 and 0.52).
* Excluded: Rayleigh–Jeans (+2.735 × 10⁷ kJy/sr) and the Wien form at the spectral peak (−21720 kJy/sr,
  compared with the peak residual −10 ± 18).
* Worked numbers: c₂ = hc/k, Wien's peak c₂/5, the two-colour pyrometer inversion.
-/

namespace WikiPhysics.WienApproximation

axiom resid : ℝ
axiom resid_measured : (pm (-6) 35).mem resid

theorem wien_tail_within_error_bar (y : ℝ) (h1 : 0.50 < y) (h2 : y < 0.52) : (pm (-6) 35).mem (-y) := by
  constructor
  · change (-6:ℝ) - 35 ≤ _; linarith
  · change _ ≤ (-6:ℝ) + 35; linarith

theorem rayleigh_jeans_excluded : ¬ (pm (-6) 35).mem 2.735e7 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem wien_at_peak_excluded : ¬ (pm (-10) 18).mem (-21720) := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

/-- Wien's peak λT = c₂/5 = 2877.55 μm·K (Planck: 2897.77). -/
theorem wien_peak : 0.0028775 < h * c / kB / 5 ∧ h * c / kB / 5 < 0.0028776 := by
  unfold h c kB; constructor <;> norm_num

/-- Error of the approximation is 1/(eˣ − 1): below 1 % once eˣ > 101. -/
theorem relative_error (E : ℝ) (hE : 101 < E) : 1 / (E - 1) < 0.01 := by
  rw [div_lt_iff₀ (by linarith)]; linarith

/-- Two-colour pyrometer: T = c₂ (1/λ₁ − 1/λ₂)/ln(...) ≈ 2000 K. -/
theorem pyrometer : (1999.9 : ℝ) < 14387.77 * 0.42735 / 3.0744 ∧ (14387.77 : ℝ) * 0.42735 / 3.0744 < 2000.0 := by
  constructor <;> norm_num

end WikiPhysics.WienApproximation
