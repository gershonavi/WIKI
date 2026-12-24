import WikiPhysics.Basic

/-!
# Bekenstein bound — black holes saturate it, ordinary matter is far below it

Bound: S/k_B ≤ 2π R E/(ħ c).

* `black_hole_saturates`: with R = 2GM/c² and E = Mc² the bound equals the Bekenstein–Hawking
  entropy 4πGM²/(ħc) exactly (algebra, for all positive G, M, c, ħ).
* `one_kg_one_metre`: for E = (1 kg)c² and R = 1 m the bound 2πRE/(ħc) = 4π²c/h (in units of
  k_B) lies between 1.786 × 10⁴³ and 1.787 × 10⁴³ (exact SI h and c, π bounds).
* Experimental axiom: the standard molar entropy of N₂ gas at 298.15 K and 1 bar,
  191.61 J mol⁻¹ K⁻¹ (NIST), with *our* bar ± 0.01.
* `air_far_below`: one cubic metre of nitrogen at room conditions (41.6 mol) has
  S/k_B = n N_A S_m/R below 10²⁷, far below its bound (> 10⁴³ with R = 0.62 m, E = 1.16 kg · c²,
  `air_bound_large`). This checks consistency (the measured entropy obeys the bound), not the
  value of the bound itself.
-/

namespace WikiPhysics.BekensteinBound

theorem black_hole_saturates (G M cc hbar : ℝ) (hG : 0 < G) (hM : 0 < M) (hc : 0 < cc) (hh : 0 < hbar) :
    2 * Real.pi * (2 * G * M / cc ^ 2) * (M * cc ^ 2) / (hbar * cc) =
      4 * Real.pi * G * M ^ 2 / (hbar * cc) := by
  have : cc ≠ 0 := ne_of_gt hc
  field_simp
  ring

theorem one_kg_one_metre : (1.786e43 : ℝ) < 4 * Real.pi ^ 2 * c / h ∧
    4 * Real.pi ^ 2 * c / h < 1.787e43 := by
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  unfold c h
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith

def barSm : Bar := ⟨191.61 - 0.01, 191.61 + 0.01⟩
axiom SmN2 : ℝ
axiom SmN2_measured : barSm.mem SmN2

theorem air_far_below (s : ℝ) (hs : barSm.mem s) : 41.6 * NA * s / R < 1e27 := by
  obtain ⟨-, h2⟩ := hs
  norm_num [barSm] at h2
  unfold R kB NA
  rw [div_lt_iff₀ (by norm_num)]
  nlinarith

theorem air_bound_large : (1e43 : ℝ) < 2 * 3.14 * 0.62 * 1.16 * c / (h / (2 * 3.15)) := by
  unfold c h; norm_num

end WikiPhysics.BekensteinBound
