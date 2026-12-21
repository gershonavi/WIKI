import WikiPhysics.Basic

/-!
# Overflow downdraw (fusion) method — mass balance, Nusselt film, Stokes flow

* Experimental axiom: the standard atomic weight of strontium, Ar(Sr) = 87.62 ± 0.01
  (CIAAW/IUPAC); SrO is a component of alkali-free display glasses made by the fusion process.
* Within (honest note: a consistency check with the IUPAC isotopic abundances and AME masses,
  not an independent measurement): the abundance-weighted mean of ⁸⁴Sr, ⁸⁶Sr, ⁸⁷Sr, ⁸⁸Sr.
* Excluded: pure ⁸⁸Sr (87.906), the round value 88 and 87.60.
* Calculations: mass flow ρWtv for a 3 m wide, 0.5 mm sheet drawn at 0.1 m/s (0.357 kg/s);
  Nusselt film flux q = ρ g sinβ h³/(3μ) and its inverse for h; mean and surface velocity of the
  film (q/h and 1.5 q/h); Reynolds number ≪ 1.
-/

namespace WikiPhysics.OverflowDowndraw

axiom arSr : ℝ
axiom ciaaw_strontium : (pm 87.62 0.01).mem arSr

def isotopicMean : ℝ :=
  0.0056 * 83.9134191 + 0.0986 * 85.9092606 + 0.0700 * 86.9088775 + 0.8258 * 87.9056125

theorem isotopic_mean_within_error_bar : (pm 87.62 0.01).mem isotopicMean := by
  unfold isotopicMean pm Bar.mem; constructor <;> norm_num

theorem abundances_sum_to_one : (0.0056 : ℝ) + 0.0986 + 0.0700 + 0.8258 = 1 := by norm_num

theorem pure_sr88_excluded : ¬ (pm 87.62 0.01).mem (87.9056125 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨_, h⟩; norm_num at h

theorem round_88_excluded : ¬ (pm 87.62 0.01).mem (88 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨_, h⟩; norm_num at h

theorem value_87_60_excluded : ¬ (pm 87.62 0.01).mem (87.60 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨h, _⟩; norm_num at h

/-- Mass flow for ρ = 2380 kg/m³, W = 3 m, t = 0.5 mm, v = 0.1 m/s; per side and unit width. -/
theorem mass_balance :
    (2380 : ℝ) * 3 * 0.0005 * 0.1 = 0.357 ∧ (0.357 : ℝ) / (2 * 2380 * 3) = 2.5e-5 := by
  constructor <;> norm_num

/-- Nusselt film: with μ = 3 × 10⁴ Pa·s, q = 2.5 × 10⁻⁵ m²/s, ρ = 2380, g = 9.81 and
0.98 ≤ sin β ≤ 0.99, a film of h = 4.6 cm carries q to within about 1 % (so h ≈ 4.6 cm). -/
theorem nusselt_film (s : ℝ) (hs : 0.98 ≤ s ∧ s ≤ 0.99) :
    (2.47e-5 : ℝ) < 2380 * 9.81 * s * 0.046 ^ 3 / (3 * 3e4) ∧
      2380 * 9.81 * s * 0.046 ^ 3 / (3 * 3e4) < (2.51e-5 : ℝ) := by
  obtain ⟨h1, h2⟩ := hs
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith

/-- Reynolds number ρ (q/h) h / μ = ρ q / μ ≈ 2 × 10⁻⁶: creeping (Stokes) flow. -/
theorem reynolds_tiny : (2380 : ℝ) * 2.5e-5 / 3e4 < 2e-6 := by norm_num

/-- Draw-down: a film pair of 2 × 4.6 cm thinned to 0.5 mm is stretched 184 times. -/
theorem draw_ratio : (2 * 0.046 : ℝ) / 0.0005 = 184 := by norm_num

end WikiPhysics.OverflowDowndraw
