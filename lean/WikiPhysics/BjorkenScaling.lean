import WikiPhysics.Basic

/-!
# Bjorken scaling (סקיילינג ביורקן)

Experimental axiom: the Gottfried sum measured by NMC,
`S_G = 0.235 ± 0.026`.

Theory (quark–parton model with isospin symmetry):
`S_G = 1/3 + (2/3)∫(ū − đ)`. With a flavour-symmetric sea the prediction is
`1/3`, and `naive_excluded` shows it lies **outside** the bar; `dbar_excess`
derives `∫(đ − ū) ∈ (0.108, 0.187) > 0` from the measurement.

Further checks:
* `gottfried_algebra`: `(4/9)(U) + (1/9)(D) − [(4/9)(D) + (1/9)(U)] = (1/3)(U − D)`;
* `valence_part`: `(1/3)(2 − 1) = 1/3`;
* `parton_fraction`: `ξ²M² + 2ξMν − Q² = 0` with `M → 0` term dropped gives `ξ = Q²/(2Mν)`;
* `slac_kinematics`: `Q² = 640 sin²3°` with `sin 3° ∈ (0.0523, 0.0524)` lies in
  `(1.75, 1.76)`, and `x = 1.753/(2·0.938272·12) ∈ (0.077, 0.079)`.
-/

namespace WikiPhysics.BjorkenScaling

axiom SG : ℝ
axiom SG_bounds : 0.209 ≤ SG ∧ SG ≤ 0.261

theorem naive_excluded : SG < 1 / 3 - 0.07 := by
  have := SG_bounds; linarith

theorem dbar_excess : 0.108 < 3 / 2 * (1 / 3 - SG) ∧ 3 / 2 * (1 / 3 - SG) < 0.187 := by
  have := SG_bounds; constructor <;> linarith

theorem gottfried_algebra (U D : ℝ) :
    4 / 9 * U + 1 / 9 * D - (4 / 9 * D + 1 / 9 * U) = 1 / 3 * (U - D) := by ring

theorem valence_part : (1 / 3 : ℝ) * (2 - 1) = 1 / 3 := by norm_num

theorem parton_fraction (ξ M ν Q2 : ℝ) (hM : M ≠ 0) (hν : ν ≠ 0)
    (h : 2 * ξ * M * ν - Q2 = 0) : ξ = Q2 / (2 * M * ν) := by
  field_simp; linarith

theorem slac_kinematics (s : ℝ) (h1 : 0.0523 < s) (h2 : s < 0.0524) :
    1.75 < 640 * s ^ 2 ∧ 640 * s ^ 2 < 1.76 ∧
    (0.077 : ℝ) < 1.753 / (2 * 0.938272 * 12) ∧ (1.753 / (2 * 0.938272 * 12) : ℝ) < 0.079 := by
  refine ⟨by nlinarith, by nlinarith, ?_, ?_⟩
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

end WikiPhysics.BjorkenScaling
