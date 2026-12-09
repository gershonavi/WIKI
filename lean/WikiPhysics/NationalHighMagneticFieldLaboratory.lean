import WikiPhysics.Basic

/-!
# National High Magnetic Field Laboratory — strong fields and magnetic resonance

* Experimental axiom: the electron anomaly a_e = (g − 2)/2 = 0.00115965218059 ± 0.00000000000013
  (X. Fan et al., Phys. Rev. Lett. 130, 071801 (2023)), measured by magnetic resonance in a Penning trap.
* Theory: QED to fourth order in α/π (mass-independent coefficients 1/2, −0.328478965579193,
  1.181241456587, −1.9122457649), with α/π = 0.0023228194637 (α⁻¹ = 137.035999206).
  The muon, tau and hadronic loops and higher orders (≈ 5 × 10⁻¹²) are not included, so we attach a theory bar
  of 10⁻¹¹ and prove the measurement lies inside it (stated in the article).
* Excluded: Dirac's g = 2 (a_e = 0) and Schwinger's first-order value alone.
* Worked numbers: the magnetic pressure B²/2μ₀ at 45 T, the field of a 900 MHz NMR magnet.
-/

namespace WikiPhysics.NationalHighMagneticFieldLaboratory

axiom ae : ℝ
axiom ae_measured : (pm 0.00115965218059 0.00000000000013).mem ae

def x : ℝ := 0.0023228194637
def qed4 : ℝ := 0.5 * x - 0.328478965579193 * x ^ 2 + 1.181241456587 * x ^ 3 - 1.9122457649 * x ^ 4

theorem qed_within_error_bar : (pm qed4 1e-11).mem ae := by
  obtain ⟨h1, h2⟩ := ae_measured
  change (0.00115965218059:ℝ) - 0.00000000000013 ≤ ae at h1
  change ae ≤ (0.00115965218059:ℝ) + 0.00000000000013 at h2
  have b1 : qed4 - 1e-11 < 0.00115965218059 - 0.00000000000013 := by unfold qed4 x; norm_num
  have b2 : (0.00115965218059:ℝ) + 0.00000000000013 < qed4 + 1e-11 := by unfold qed4 x; norm_num
  constructor
  · change qed4 - 1e-11 ≤ ae; linarith
  · change ae ≤ qed4 + 1e-11; linarith

theorem dirac_excluded : ¬ (pm 0.00115965218059 0.00000000000013).mem 0 := by
  rintro ⟨h1, _⟩; norm_num at h1

theorem schwinger_alone_excluded : ¬ (pm 0.00115965218059 0.00000000000013).mem (0.5 * x) := by
  unfold x; rintro ⟨_, h2⟩; norm_num at h2

/-- Magnetic pressure at 45 T: B²/(2μ₀) between 805 and 806 MPa. -/
theorem pressure_45T : (805e6 : ℝ) < 45 ^ 2 / (2 * (4 * Real.pi * 1e-7)) ∧
    45 ^ 2 / (2 * (4 * Real.pi * 1e-7)) < (806e6 : ℝ) := by
  have p1 := Real.pi_gt_d6; have p2 := Real.pi_lt_d6
  have hd : 0 < 2 * (4 * Real.pi * 1e-7) := by positivity
  constructor
  · rw [lt_div_iff₀ hd]; nlinarith
  · rw [div_lt_iff₀ hd]; nlinarith

/-- A "900 MHz" proton NMR magnet: 900/42.577478 T, between 21.13 and 21.14. -/
theorem nmr_900 : (21.13 : ℝ) < 900 / 42.577478 ∧ (900 / 42.577478 : ℝ) < 21.14 := by
  constructor <;> norm_num

end WikiPhysics.NationalHighMagneticFieldLaboratory
