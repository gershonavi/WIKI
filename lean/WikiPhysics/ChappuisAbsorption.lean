import WikiPhysics.Basic

/-!
# Chappuis absorption (בליעת שאפואי)

**No experimental axiom.** The measured cross sections of the Chappuis band
(`σ(603 nm) = 5.23e-21 cm²`, Brion et al. 1998) and a typical ozone column of 300 Dobson units
are used as quoted inputs; nothing in the article predicts them. Exact checks:
* vertical optical depth `τ = σ N` with `N = 300 × 2.6867e16 cm⁻²`: between 0.0421 and 0.0422,
  so the vertical transmission `e^{−τ}` exceeds 0.957 (from `e^{−τ} ≥ 1 − τ`);
* tangent path through a shell between 15 and 35 km (`R = 6371 km`):
  `2(√((R+35)² − R²) − √((R+15)² − R²))` between 462 and 463 km, about 23 times the 20 km
  vertical thickness;
* photon energies `hc/λ` with `hc = 1239.84 eV nm`: 603 nm between 2.05 and 2.06 eV; the band
  edges 400 nm and 650 nm at 3.10 and 1.91 eV;
* the Hartley peak (`1.15e-17 cm²`) is about 2200 times the Chappuis maximum.
-/

namespace WikiPhysics.ChappuisAbsorption

open Real

noncomputable def tau_v : ℝ := 5.23e-21 * (300 * 2.6867e16)

theorem tau_v_bounds : (0.0421:ℝ) < tau_v ∧ tau_v < 0.0422 := by
  unfold tau_v; constructor <;> norm_num

theorem vertical_transmission : (0.957:ℝ) < Real.exp (-tau_v) := by
  have h := Real.add_one_le_exp (-tau_v)
  have hb := tau_v_bounds
  linarith [hb.2]

theorem tangent_path :
    (462:ℝ) < 2 * (Real.sqrt ((6371 + 35) ^ 2 - 6371 ^ 2) - Real.sqrt ((6371 + 15) ^ 2 - 6371 ^ 2)) ∧
      2 * (Real.sqrt ((6371 + 35) ^ 2 - 6371 ^ 2) - Real.sqrt ((6371 + 15) ^ 2 - 6371 ^ 2)) < (463:ℝ) := by
  have a1 : (668.7:ℝ) < Real.sqrt ((6371 + 35) ^ 2 - 6371 ^ 2) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have a2 : Real.sqrt ((6371 + 35) ^ 2 - 6371 ^ 2) < (668.8:ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have b1 : (437.4:ℝ) < Real.sqrt ((6371 + 15) ^ 2 - 6371 ^ 2) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have b2 : Real.sqrt ((6371 + 15) ^ 2 - 6371 ^ 2) < (437.5:ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> linarith

theorem photon_603 : (2.05:ℝ) < 1239.84 / 603 ∧ (1239.84 / 603 : ℝ) < 2.06 := by
  constructor <;> norm_num

theorem band_edges : (3.09:ℝ) < 1239.84 / 400 ∧ (1239.84 / 400 : ℝ) < 3.11 ∧
    (1.90:ℝ) < 1239.84 / 650 ∧ (1239.84 / 650 : ℝ) < 1.92 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

theorem hartley_ratio : (2190:ℝ) < 1.15e-17 / 5.23e-21 ∧ (1.15e-17 / 5.23e-21 : ℝ) < 2210 := by
  constructor <;> norm_num

end WikiPhysics.ChappuisAbsorption
