import WikiPhysics.Basic

/-!
# Hubble tension (בעיית קבוע האבל)

Experimental axioms (H0DN Collaboration, A&A 708, A166, 2026):
local distance-network value `H0_loc = 73.50 ± 0.81` and early-Universe + ΛCDM
value `H0_early = 67.24 ± 0.35` km/s/Mpc (1σ intervals).

This is a **comparison of two measurements**, not a test of a theory:
* `intervals_disjoint`: even the 3σ intervals do not overlap;
* `tension_sigma`: `(73.50 − 67.24)/√(0.81² + 0.35²) > 7` (as
  `6.26² > 49·(0.81² + 0.35²)`);
* `hubble_times`: `977.8/67.24 ∈ (14.5, 14.6)`, `977.8/73.50 ∈ (13.2, 13.4)` Gyr;
* `distance_ratio`: `73.50/67.24 ∈ (1.09, 1.10)` (a 9% distance-scale difference).
-/

namespace WikiPhysics.HubbleTension

axiom H0loc : ℝ
axiom H0early : ℝ
axiom H0loc_bounds : 72.69 ≤ H0loc ∧ H0loc ≤ 74.31
axiom H0early_bounds : 66.89 ≤ H0early ∧ H0early ≤ 67.59

theorem intervals_disjoint : (67.24 : ℝ) + 3 * 0.35 < 73.50 - 3 * 0.81 := by norm_num

theorem measured_gap : H0early < H0loc := by
  have := H0loc_bounds; have := H0early_bounds; linarith

theorem tension_sigma : 49 * ((0.81 : ℝ) ^ 2 + 0.35 ^ 2) < (73.50 - 67.24) ^ 2 := by norm_num

theorem hubble_times :
    (14.5 : ℝ) < 977.8 / 67.24 ∧ (977.8 / 67.24 : ℝ) < 14.6 ∧
    (13.2 : ℝ) < 977.8 / 73.50 ∧ (977.8 / 73.50 : ℝ) < 13.4 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

theorem distance_ratio : (1.09 : ℝ) < 73.50 / 67.24 ∧ (73.50 / 67.24 : ℝ) < 1.10 := by
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

end WikiPhysics.HubbleTension
