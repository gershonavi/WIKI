import WikiPhysics.Basic

/-!
# Nippon Sheet Glass — thallium ion exchange (SELFOC), vacuum glazing, toughened glass

* Experimental axiom: the standard atomic weight of thallium, given by CIAAW/IUPAC as the
  interval [204.382, 204.385] (the original SELFOC graded-index rods were made by exchanging
  Tl⁺ ions into glass).
* Within (honest note: a consistency check with the IUPAC representative isotopic composition
  and the AME masses, not an independent measurement): 0.2952·m(²⁰³Tl) + 0.7048·m(²⁰⁵Tl).
* Excluded: pure ²⁰⁵Tl (204.974), pure ²⁰³Tl (202.972) and the round value 204.
* Calculations: radiative gap conductance 4σT³/(1/ε₁ + 1/ε₂ − 1) for clear and low-e panes,
  pillar conductance 2ka/λ², the mean free path of air at 0.1 Pa, the parabolic stress
  profile of toughened glass (zero net force, surface = −2 × centre, zero at 1/√3), the
  photon energy threshold of TiO₂, and the SELFOC pitch and quarter-pitch focal length.
-/

namespace WikiPhysics.NipponSheetGlass

/-- CIAAW interval for Ar(Tl). -/
def tlBar : Bar := ⟨204.382, 204.385⟩

axiom arTl : ℝ
axiom ciaaw_thallium : tlBar.mem arTl

def isotopicMean : ℝ := 0.2952 * 202.9723446 + 0.7048 * 204.9744278

theorem isotopic_mean_within_error_bar : tlBar.mem isotopicMean := by
  unfold isotopicMean tlBar Bar.mem; constructor <;> norm_num

theorem pure_tl205_excluded : ¬ tlBar.mem (204.9744278 : ℝ) := by
  unfold tlBar Bar.mem; rintro ⟨_, h⟩; norm_num at h

theorem pure_tl203_excluded : ¬ tlBar.mem (202.9723446 : ℝ) := by
  unfold tlBar Bar.mem; rintro ⟨h, _⟩; norm_num at h

theorem round_204_excluded : ¬ tlBar.mem (204 : ℝ) := by
  unfold tlBar Bar.mem; rintro ⟨h, _⟩; norm_num at h

/-- Radiative conductance of the gap at 288 K: 4σT³ ≈ 5.418; clear/clear ≈ 3.92; low-e ≈ 0.215. -/
theorem radiative_gap :
    (5.41 : ℝ) < 4 * 5.670374419e-8 * 288 ^ 3 ∧ 4 * 5.670374419e-8 * 288 ^ 3 < (5.42 : ℝ) ∧
      (3.92 : ℝ) < 4 * 5.670374419e-8 * 288 ^ 3 / (1 / 0.84 + 1 / 0.84 - 1) ∧
      4 * 5.670374419e-8 * 288 ^ 3 / (1 / 0.84 + 1 / 0.84 - 1) < (3.93 : ℝ) ∧
      (0.214 : ℝ) < 4 * 5.670374419e-8 * 288 ^ 3 / (1 / 0.04 + 1 / 0.84 - 1) ∧
      4 * 5.670374419e-8 * 288 ^ 3 / (1 / 0.04 + 1 / 0.84 - 1) < (0.216 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Pillars of radius 0.25 mm on a 20 mm grid in glass with k = 1 W/(m K). -/
theorem pillar_conductance : (2 : ℝ) * 1 * 0.00025 / 0.02 ^ 2 = 1.25 := by norm_num

/-- Mean free path of air (d = 0.37 nm) at 293 K and 0.1 Pa is several centimetres. -/
theorem mean_free_path_long :
    (0.06 : ℝ) < 1.380649e-23 * 293 / (1.4143 * 3.1416 * (3.7e-10) ^ 2 * 0.1) ∧
      1.380649e-23 * 293 / (1.4142 * 3.1415 * (3.7e-10) ^ 2 * 0.1) < (0.07 : ℝ) := by
  constructor <;> norm_num

/-- Parabolic residual stress σ(u) = σₜ(1 − 3u²): zero net force over u ∈ [−1, 1]
(antiderivative u − u³), surface value −2σₜ, zero at u² = 1/3. -/
theorem tempered_profile :
    ((1 : ℝ) - 1 ^ 3) - ((-1) - (-1) ^ 3) = 0 ∧ (1 : ℝ) - 3 * 1 ^ 2 = -2 ∧
      (1 : ℝ) - 3 * (1 / 3) = 0 ∧ (50 : ℝ) * (1 - 3 * 1 ^ 2) = -100 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Photocatalytic TiO₂ (3.2 eV): λ = hc/E ≈ 387 nm, in the near ultraviolet. -/
theorem tio2_threshold :
    (387 : ℝ) < h * c / (3.2 * e) * 1e9 ∧ h * c / (3.2 * e) * 1e9 < (388 : ℝ) := by
  unfold h c e; constructor <;> norm_num

/-- SELFOC with √A = 0.326 /mm: quarter pitch π/(2√A) between 4.81 and 4.82 mm;
focal length 1/(n₀√A) with n₀ = 1.608 is about 1.91 mm. -/
theorem selfoc_quarter_pitch :
    (4.81 : ℝ) < Real.pi / (2 * 0.326) ∧ Real.pi / (2 * 0.326) < (4.82 : ℝ) ∧
      (1.90 : ℝ) < 1 / (1.608 * 0.326) ∧ 1 / (1.608 * 0.326) < (1.91 : ℝ) := by
  have h1 := Real.pi_gt_d4; have h2 := Real.pi_lt_d4
  refine ⟨?_, ?_, by norm_num, by norm_num⟩
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith

end WikiPhysics.NipponSheetGlass
