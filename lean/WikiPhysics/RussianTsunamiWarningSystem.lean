import WikiPhysics.Basic

/-!
# Russian Tsunami Warning System — the time budget of a near-field tsunami

* Experimental axiom: the 29 July 2025 Kamchatka (Mw 8.8) tsunami reached Henslung Cove, British Columbia,
  6 h 24 min after the main shock (Canadian Tech. Rep. Hydrogr. Ocean Sci. 417), read to the minute:
  6.4 ± 0.0167 h.
* Theory: shallow-water speed √(gh) over the 4262 km great-circle path with a path-mean depth of 3.5 km
  (an assumption stated in the article: the route crosses the shallower northern Pacific) → 6.389 h — inside.
  This is a consistency check of √(gh) with a stated depth, not an independent prediction.
* Excluded: a full-depth (5 km) deep-Pacific path (5.35 h).
* Worked numbers: the warning window at 100 km, M_w = (2/3)(log₁₀M₀ − 9.1) for 1952.
-/

namespace WikiPhysics.RussianTsunamiWarningSystem

axiom t : ℝ
axiom t_measured : (pm 6.4 0.0167).mem t

noncomputable def tSq (h : ℝ) : ℝ := (4262e3) ^ 2 / (9.81 * h) / 3600 ^ 2

theorem depth_3500 : (6.385 : ℝ) ^ 2 < tSq 3500 ∧ tSq 3500 < (6.393 : ℝ) ^ 2 := by
  unfold tSq; constructor <;> norm_num

theorem shallow_water_within_error_bar (s : ℝ) (hs : 0 < s) (h : s ^ 2 = tSq 3500) :
    (pm 6.4 0.0167).mem s := by
  obtain ⟨a, b⟩ := depth_3500
  have l : (6.385 : ℝ) < s := by
    by_contra hc; push_neg at hc
    have : s ^ 2 ≤ 6.385 ^ 2 := pow_le_pow_left₀ hs.le hc 2
    linarith
  have u : s < (6.393 : ℝ) := by
    by_contra hc; push_neg at hc
    have : (6.393:ℝ) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (by norm_num) hc 2
    linarith
  constructor
  · change (6.4:ℝ) - 0.0167 ≤ s; linarith
  · change s ≤ (6.4:ℝ) + 0.0167; linarith

theorem deep_pacific_excluded (s : ℝ) (hs : 0 < s) (h : s ^ 2 = tSq 5000) : ¬ (pm 6.4 0.0167).mem s := by
  have hb : tSq 5000 < (5.4 : ℝ) ^ 2 := by unfold tSq; norm_num
  rintro ⟨h1, _⟩; change (6.4:ℝ) - 0.0167 ≤ s at h1
  have : (6.3833:ℝ) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
  nlinarith

/-- Warning window at 100 km over 2000 m of water: 10⁵/√(9.81·2000) > 700 s while the P wave takes 10⁵/7000 < 15 s. -/
theorem window : (700 : ℝ) ^ 2 < (1e5) ^ 2 / (9.81 * 2000) ∧ (1e5 / 7000 : ℝ) < 15 := by
  constructor <;> norm_num

/-- 1952: M₀ = 4×10¹⁰ · 700e3 · 175e3 · 7 N·m. -/
theorem moment_1952 : (4e10 : ℝ) * (700e3 * 175e3) * 7 = 3.43e22 := by norm_num

end WikiPhysics.RussianTsunamiWarningSystem
