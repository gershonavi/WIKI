import WikiPhysics.Basic

/-!
# Cosmic distance ladder (סולם המרחקים הקוסמי)

Checks of the worked examples of the article.

* **Radar**: the round-trip light time to Venus at 0.277 au is between 276 and 277 s
  (`1 au = 149 597 870 700 m`, exact).
* **Parsec** `= (648000/π) au`: between `3.0855 × 10¹⁶` and `3.0859 × 10¹⁶ m`.
* **Parallax**: `p = 0.7685″` gives `d = 1/p` between 1.301 and 1.302 pc.
* **Distance modulus**: `5 log₁₀(d/10 pc) = 30` for `d = 10⁷ pc` (exact, via `logb`).
* **Hubble's law**: `z = 0.01`, `H₀ = 70`: `cz/H₀` between 42.8 and 42.9 Mpc.

**Experimental axioms**: two determinations of the Hubble constant, the local
Cepheid–supernova ladder (SH0ES 2022, `73.04 ± 1.04 km/s/Mpc`) and the Planck 2018 CMB fit
within ΛCDM (`67.4 ± 0.5`), values and bars as quoted from memory. We prove that the two
intervals are disjoint (`hubble_tension`): the "Hubble tension". No theory in this file
predicts either value.
-/

namespace WikiPhysics.CosmicDistanceLadder

open WikiPhysics Real

def au : ℝ := 149597870700

theorem radar_venus : 276 < 2 * 0.277 * au / c ∧ 2 * 0.277 * au / c < 277 := by
  unfold au c; constructor <;> norm_num

noncomputable def parsec : ℝ := 648000 / π * au

theorem parsec_bounds : 3.0855e16 < parsec ∧ parsec < 3.0859e16 := by
  have p1 := pi_gt_d4; have p2 := pi_lt_d4
  have hp : 0 < π := pi_pos
  unfold parsec au
  rw [div_mul_eq_mul_div]
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

theorem proxima : 1.301 < (1 : ℝ) / 0.7685 ∧ (1 : ℝ) / 0.7685 < 1.302 := by
  constructor <;> norm_num

theorem modulus_example : 5 * Real.logb 10 ((10 : ℝ) ^ (7 : ℝ) / 10) = 30 := by
  rw [show (10 : ℝ) ^ (7 : ℝ) / 10 = (10 : ℝ) ^ (6 : ℝ) by
    rw [show (7 : ℝ) = 6 + 1 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one]
    field_simp]
  rw [Real.logb_rpow (by norm_num) (by norm_num)]
  norm_num

theorem hubble_example : (42.8 : ℝ) < 0.01 * 299792.458 / 70 ∧ (0.01 : ℝ) * 299792.458 / 70 < 42.9 := by
  constructor <;> norm_num

axiom H0ladder : ℝ
axiom H0ladder_bar : (pm 73.04 1.04).mem H0ladder
axiom H0cmb : ℝ
axiom H0cmb_bar : (pm 67.4 0.5).mem H0cmb

theorem hubble_tension : H0cmb < H0ladder ∧ 4 < H0ladder - H0cmb := by
  obtain ⟨a1, a2⟩ := H0ladder_bar
  obtain ⟨b1, b2⟩ := H0cmb_bar
  constructor <;> linarith

end WikiPhysics.CosmicDistanceLadder
