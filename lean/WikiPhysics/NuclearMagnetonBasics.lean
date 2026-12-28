import Mathlib

/-!
# Nuclear magneton — מגנטון גרעיני

e, ħ, k_B are exact SI constants up to rounding of ħ; the proton mass is the rounded CODATA value.

* `loop`: μ = I π r² with I = ev/(2πr) and L = mvr gives μ = e L/(2m). `muN_bounds`: eħ/(2m_p) = 5.0507–5.0508·10⁻²⁷ J/T.
* `quark_model`: with μ_u = 2k/3, μ_d = −k/3 the ratio μ_n/μ_p is −2/3; `quark_error`: the measured ratio differs by 2.6–2.8 %.
* `neutron_1940_within_error_bar`: the modern 1.91304276 lies inside the PUBLISHED 1.93 ± 0.02 (axiom, Alvarez and Bloch 1940);
  `quark_1940_excluded`: (2/3)·2.79285 = 1.862 does not.
* `deuteron`: the D-state estimate 3.9 %; `resonance`, `polarisation`: 42.57–42.58 MHz/T and 4.9·10⁻⁶.
-/

namespace WikiPhysics.NuclearMagnetonBasics

noncomputable section

theorem loop (e m v r : ℝ) (hr : r ≠ 0) (hm : m ≠ 0) : e * v / (2 * Real.pi * r) * (Real.pi * r ^ 2) = e / (2 * m) * (m * v * r) := by
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  first | (field_simp; done) | (field_simp; ring)

def muN : ℝ := 1.602176634e-19 * 1.054571817e-34 / (2 * 1.67262192e-27)

theorem muN_bounds : 5.0507e-27 < muN ∧ muN < 5.0508e-27 := by unfold muN; constructor <;> norm_num

theorem bohr_ratio (e h mp me : ℝ) (he : e ≠ 0) (hh : h ≠ 0) (h1 : mp ≠ 0) (h2 : me ≠ 0) : (e * h / (2 * me)) / (e * h / (2 * mp)) = mp / me := by
  first | (field_simp; done) | (field_simp; ring)

theorem quark_model (k : ℝ) (hk : k ≠ 0) :
    4 / 3 * (2 / 3 * k) - 1 / 3 * (-1 / 3 * k) = k ∧ (4 / 3 * (-1 / 3 * k) - 1 / 3 * (2 / 3 * k)) / k = -2 / 3 := by
  constructor
  · ring
  · rw [div_eq_iff hk]; ring

theorem quark_error : (0.026 : ℝ) < 1.91304276 / 2.79284734 / (2 / 3) - 1 ∧ (1.91304276 : ℝ) / 2.79284734 / (2 / 3) - 1 < 0.028 := by constructor <;> norm_num

axiom neutron1940 : ℝ
axiom neutron1940_bar : |neutron1940 - 1.93| ≤ 0.02

theorem neutron_1940_within_error_bar : |(1.91304276 : ℝ) - 1.93| ≤ 0.02 := by rw [abs_le]; constructor <;> norm_num

theorem quark_1940_excluded : (2 : ℝ) / 3 * 2.79284734 < neutron1940 := by
  have h := abs_le.mp neutron1940_bar
  have k : (2 : ℝ) / 3 * 2.79284734 < 1.91 := by norm_num
  linarith [h.1]

theorem deuteron : (0.8798 : ℝ) < 2.79284734 - 1.91304276 ∧ (0.039 : ℝ) < (0.87980 - 0.85744) / (1.5 * (0.87980 - 0.5)) ∧
    ((0.87980 : ℝ) - 0.85744) / (1.5 * (0.87980 - 0.5)) < 0.040 := by refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- 2 μ_p/h in MHz per tesla -/
theorem resonance : 42.57 < 2 * 2.79284734 * muN / 6.62607015e-34 / 1e6 ∧ 2 * 2.79284734 * muN / 6.62607015e-34 / 1e6 < 42.58 := by
  unfold muN; constructor <;> norm_num

theorem polarisation : 4.9e-6 < 2.79284734 * muN * 1.5 / (1.380649e-23 * 310) ∧ 2.79284734 * muN * 1.5 / (1.380649e-23 * 310) < 5.0e-6 := by
  unfold muN; constructor <;> norm_num

/-- nuclear demagnetisation of copper: μB/(kT) at 8 T and 10 mK, and the final temperature in kelvin -/
theorem copper : 0.64 < 2.22 * muN * 8 / (1.380649e-23 * 0.01) ∧ 2.22 * muN * 8 / (1.380649e-23 * 0.01) < 0.66 ∧ (0.01 : ℝ) * 0.03 / 8 = 3.75e-5 := by
  unfold muN; refine ⟨by norm_num, by norm_num, by norm_num⟩

theorem quark_mass : (335 : ℝ) < 938.272 / 2.79285 ∧ (938.272 : ℝ) / 2.79285 < 336 := by constructor <;> norm_num

end

end WikiPhysics.NuclearMagnetonBasics
