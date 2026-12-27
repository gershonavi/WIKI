import WikiPhysics.Basic

/-!
# Tau lepton — טאו (חלקיק)

* `universality`: Γ = G²m⁵/(192π³) for both leptons gives τ_τ = τ_μ B (m_μ/m_τ)⁵.
* `color_count`: 1/(1.973 + 3) ≈ 20.1 %, 1/(1.973 + 3.64) ≈ 17.8 %; `one_color`: one colour would give about 34 %.
* `pion_energy`, `decay_length`, `threshold`, `e_mu_fraction`: worked numbers.
* `koide`: Koide's ratio, cleared of roots, using bounds on the three square roots.

**Experimental axioms** (PDG 2018 values, published bars): lifetime of the tau 2.903 ± 0.005 (10⁻¹³ s) and branching ratio to an
electron 0.1782 ± 0.0004. The masses 105.6584 and 1776.86 MeV and the muon lifetime 2.196981 µs are entered as numbers.
`universality_within`: for all values in the bars the prediction and the measurement differ by less than 0.02 × 10⁻¹³ s (0.7 %, OUR tolerance; it
contains the bar of B and the neglected radiative corrections). `consistent`: some B inside its bar gives a lifetime inside its bar.
`no_mass_dependence_excluded`: without the fifth power the lifetime would be a million times too long.

**Not checked:** the formula for Γ itself, the QCD correction 3.64.
-/

namespace WikiPhysics.TauLepton

noncomputable section

theorem universality (G k mm mt tm tt B : ℝ) (hG : G ≠ 0) (hk : k ≠ 0) (hm : mm ≠ 0) (hmt : mt ≠ 0) (htm : tm ≠ 0) (htt : tt ≠ 0)
    (h1 : 1 / tm = G ^ 2 * mm ^ 5 / k) (h2 : B / tt = G ^ 2 * mt ^ 5 / k) : tt = tm * B * (mm / mt) ^ 5 := by
  have e1 : k = tm * (G ^ 2 * mm ^ 5) := by
    rw [div_eq_div_iff htm hk] at h1; linarith
  have e2 : B * k = G ^ 2 * mt ^ 5 * tt := by
    rw [div_eq_div_iff htt hk] at h2; exact h2
  have hG2 : G ^ 2 ≠ 0 := pow_ne_zero 2 hG
  have h5 : mt ^ 5 ≠ 0 := pow_ne_zero 5 hmt
  have e3 : tt * mt ^ 5 = tm * B * mm ^ 5 := by
    have : G ^ 2 * (tt * mt ^ 5) = G ^ 2 * (tm * B * mm ^ 5) := by
      rw [e1] at e2; linarith
    exact mul_left_cancel₀ hG2 this
  rw [div_pow, mul_div_assoc', eq_div_iff h5]; exact e3

/-- prediction in units of 10⁻¹³ s -/
def pred (B : ℝ) : ℝ := 2.196981e7 * B * (105.6584 / 1776.86) ^ 5

axiom tau_life : ℝ
/-- (2.903 ± 0.005) × 10⁻¹³ s -/
axiom tau_life_bar : (pm 2.903 0.005).mem tau_life
axiom B_e : ℝ
/-- 0.1782 ± 0.0004 -/
axiom B_e_bar : (pm 0.1782 0.0004).mem B_e

theorem slope : (16.33 : ℝ) < 2.196981e7 * (105.6584 / 1776.86) ^ 5 ∧ 2.196981e7 * (105.6584 / 1776.86) ^ 5 < (16.34 : ℝ) := by
  constructor <;> norm_num

theorem universality_within : |pred B_e - tau_life| < 0.02 := by
  obtain ⟨a, b⟩ := tau_life_bar
  obtain ⟨p, q⟩ := B_e_bar
  simp only [pm] at a b p q
  obtain ⟨s1, s2⟩ := slope
  have e : pred B_e = B_e * (2.196981e7 * (105.6584 / 1776.86) ^ 5) := by unfold pred; ring
  rw [e]
  set s := 2.196981e7 * (105.6584 / 1776.86 : ℝ) ^ 5 with hs
  rw [abs_lt]; constructor <;> nlinarith

theorem consistent : (pm 0.1782 0.0004).mem 0.17795 ∧ (pm 2.903 0.005).mem (pred 0.17795) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · norm_num [pm]
  · norm_num [pm]
  · norm_num [pm, pred]
  · norm_num [pm, pred]

theorem no_mass_dependence_excluded : 1e6 * tau_life < 2.196981e7 * 0.1782 := by
  obtain ⟨_, b⟩ := tau_life_bar
  simp only [pm] at b
  linarith

theorem color_count : |1 / (1.973 + 3) - (0.2011 : ℝ)| < 0.0001 ∧ |1 / (1.973 + 3.64) - (0.1782 : ℝ)| < 0.0001 ∧
    1 / 3 < 1 / (1.973 + 1 : ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_lt]; constructor <;> norm_num
  · rw [abs_lt]; constructor <;> norm_num
  · norm_num

theorem pion_energy : |(1776.86 ^ 2 + 139.57 ^ 2) / (2 * 1776.86) - (893.9 : ℝ)| < 0.1 := by
  rw [abs_lt]; constructor <;> norm_num

theorem decay_length : |c * 2.903e-13 * 1e6 - 87.03| < 0.01 := by
  unfold c; rw [abs_lt]; constructor <;> norm_num

theorem threshold : 2 * 1776.86 < (3730 : ℝ) ∧ (3553 : ℝ) < 2 * 1776.86 := by norm_num

theorem e_mu_fraction : |2 * 0.1782 * 0.1739 - (0.062 : ℝ)| < 0.0001 := by rw [abs_lt]; constructor <;> norm_num

theorem koide (a b d : ℝ) (ha : 0.71484 < a ∧ a < 0.71485) (hb : 10.27902 < b ∧ b < 10.27903) (hd : 42.15281 < d ∧ d < 42.15282) :
    0.66665 * (a + b + d) ^ 2 < 0.511 + 105.6584 + 1776.86 ∧ 0.510 + 105.6583 + 1776.85 < 0.66668 * (a + b + d) ^ 2 := by
  have h1 : a + b + d < 53.1467 := by linarith
  have h2 : 53.14667 < a + b + d := by linarith
  constructor <;> nlinarith

end

end WikiPhysics.TauLepton
