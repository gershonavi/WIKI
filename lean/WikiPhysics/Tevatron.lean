import WikiPhysics.Basic

/-!
# Tevatron — the Ω_b⁻ mass controversy, ring optics and the top-quark width

* Experimental axiom: Ω_b⁻ mass 6045.8 ± 0.8 MeV (Particle Data Group average, dominated by LHCb).
* CDF 2009 (6054.4 ± 6.8 MeV) agrees with it at the two-sigma level (1.26σ; it is *not* inside the one-sigma
  bar of CDF itself, which is why the theorem is stated with the 2σ window 6054.4 ± 13.6).
* DØ 2008 (6165 ± 16.4 MeV, stat and syst in quadrature) is excluded even at three sigma.
* The DØ–CDF tension: 110.6 / 17.75 > 6.2.
* Ring numbers: bending radius ρ = 980/(0.299792458·4.2) ≈ 778 m, revolution frequency, proton vs electron
  synchrotron loss ratio (m_p/m_e)⁴.
* Second axiom: top width 1.42 (+0.19, −0.15) GeV; the leading-order formula G_F m_t³/(8π√2)(1−x)²(1+2x)
  gives 1.48 GeV, inside; dropping the W-mass factors (1.69 GeV) is excluded.
-/

namespace WikiPhysics.Tevatron

axiom mOmegaB : ℝ
axiom mOmegaB_measured : (pm 6045.8 0.8).mem mOmegaB

/-- CDF is within its own two-sigma window of every value allowed by the world average. -/
theorem cdf_within_error_bar : (pm 6054.4 13.6).mem mOmegaB := by
  obtain ⟨h1, h2⟩ := mOmegaB_measured
  change (6045.8:ℝ) - 0.8 ≤ mOmegaB at h1
  change mOmegaB ≤ (6045.8:ℝ) + 0.8 at h2
  constructor
  · change (6054.4:ℝ) - 13.6 ≤ mOmegaB; linarith
  · change mOmegaB ≤ (6054.4:ℝ) + 13.6; linarith

/-- DØ is excluded even with a three-sigma window. -/
theorem d0_excluded : ¬ (pm 6165 (3 * 16.4)).mem mOmegaB := by
  obtain ⟨_, h2⟩ := mOmegaB_measured
  change mOmegaB ≤ (6045.8:ℝ) + 0.8 at h2
  rintro ⟨h1, _⟩
  change (6165:ℝ) - 3 * 16.4 ≤ mOmegaB at h1
  linarith

/-- The two Tevatron results differ by more than 6.2 standard deviations. -/
theorem d0_cdf_tension : (6.2 : ℝ) * Real.sqrt (6.8 ^ 2 + 10 ^ 2 + 13 ^ 2) < 6165 - 6054.4 := by
  have h : Real.sqrt (6.8 ^ 2 + 10 ^ 2 + 13 ^ 2 : ℝ) < 17.76 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  nlinarith

/-- Bending radius at 980 GeV in a 4.2 T field: between 778 and 779 m. -/
theorem bending_radius : (778 : ℝ) < 980 / (0.299792458 * 4.2) ∧ (980 / (0.299792458 * 4.2) : ℝ) < 779 := by
  constructor <;> norm_num

/-- Revolution frequency c / 6283 m: between 47.7 and 47.72 kHz. -/
theorem revolution : (47700 : ℝ) < 299792458 / 6283 ∧ (299792458 / 6283 : ℝ) < 47720 := by
  constructor <;> norm_num

/-- Electron-to-proton synchrotron loss ratio (m_p/m_e)⁴ exceeds 1.13·10¹³. -/
theorem loss_ratio : (1.13e13 : ℝ) < 1836.15267 ^ 4 := by norm_num

/-- Proton loss per turn at 980 GeV, 7.782e-18·980⁴/778 GeV: between 9.2 and 9.3 eV. -/
theorem proton_loss : (9.2e-9 : ℝ) < 7.782e-18 * 980 ^ 4 / 778 ∧ (7.782e-18 * 980 ^ 4 / 778 : ℝ) < 9.3e-9 := by
  constructor <;> norm_num

axiom topWidth : ℝ
axiom topWidth_measured : (Bar.mk 1.27 1.61).mem topWidth

/-- G_F m_t³ / (8π√2) in GeV, with m_t = 172.57 GeV. -/
noncomputable def A : ℝ := 1.1663788e-5 * 172.57 ^ 3 / (8 * Real.pi * Real.sqrt 2)

/-- Leading-order width, x = m_W²/m_t². -/
noncomputable def gammaLO (x : ℝ) : ℝ := A * ((1 - x) ^ 2 * (1 + 2 * x))

private lemma bounds : 3.14159 < Real.pi ∧ Real.pi < 3.1416 ∧
    1.41421 < Real.sqrt 2 ∧ Real.sqrt 2 < 1.41422 := by
  refine ⟨by linarith [Real.pi_gt_d6], by linarith [Real.pi_lt_d6], ?_, ?_⟩
  · apply Real.lt_sqrt_of_sq_lt; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

lemma A_bounds : 1.68 < A ∧ A < 1.69 := by
  obtain ⟨p1, p2, s1, s2⟩ := bounds
  have hd : 0 < 8 * Real.pi * Real.sqrt 2 := by positivity
  have u : Real.pi * Real.sqrt 2 < 3.1416 * 1.41422 :=
    mul_lt_mul'' p2 s2 (by linarith) (by linarith)
  have l : 3.14159 * 1.41421 < Real.pi * Real.sqrt 2 :=
    mul_lt_mul'' p1 s1 (by norm_num) (by norm_num)
  unfold A
  constructor
  · rw [lt_div_iff₀ hd]; nlinarith
  · rw [div_lt_iff₀ hd]; nlinarith

/-- With x = (80.3692/172.57)² ∈ [0.2168, 0.2170] the leading-order width (about 1.48 GeV) is inside the
measured range. -/
theorem lo_within_error_bar (x : ℝ) (h1 : 0.2168 ≤ x) (h2 : x ≤ 0.2170) :
    (Bar.mk 1.27 1.61).mem (gammaLO x) := by
  obtain ⟨a1, a2⟩ := A_bounds
  have hK : (1 - x) ^ 2 * (1 + 2 * x) = 1 - x ^ 2 * (3 - 2 * x) := by ring
  have hx2a : (0.2168 : ℝ) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
  have hx2b : x ^ 2 ≤ (0.2170 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) h2 2
  have lo : x ^ 2 * (3 - 2 * x) ≤ 0.2170 ^ 2 * (3 - 2 * 0.2168) :=
    mul_le_mul hx2b (by linarith) (by linarith) (by norm_num)
  have hi : 0.2168 ^ 2 * (3 - 2 * 0.2170) ≤ x ^ 2 * (3 - 2 * x) :=
    mul_le_mul hx2a (by linarith) (by norm_num) (by positivity)
  have k1 : (0.8790 : ℝ) ≤ (1 - x) ^ 2 * (1 + 2 * x) := by rw [hK]; norm_num at lo ⊢; linarith
  have k2 : (1 - x) ^ 2 * (1 + 2 * x) ≤ (0.8797 : ℝ) := by rw [hK]; norm_num at hi ⊢; linarith
  have m1 := mul_le_mul a1.le k1 (by norm_num) (by linarith)
  have m2 := mul_le_mul a2.le k2 (by linarith) (by norm_num)
  unfold gammaLO
  constructor
  · change (1.27:ℝ) ≤ _; linarith
  · change _ ≤ (1.61:ℝ); linarith

/-- Omitting the W-mass factors (x = 0) gives A ≈ 1.69 GeV, outside the measured range. -/
theorem no_w_mass_excluded : ¬ (Bar.mk 1.27 1.61).mem (gammaLO 0) := by
  obtain ⟨a1, _⟩ := A_bounds
  have e : gammaLO 0 = A := by unfold gammaLO; ring
  rw [e]
  rintro ⟨_, h⟩
  change A ≤ (1.61:ℝ) at h
  linarith

end WikiPhysics.Tevatron
