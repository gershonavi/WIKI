import WikiPhysics.Basic

/-!
# Thermal stress (מאמץ תרמי)

**No experimental axiom**: linear thermoelasticity is checked; material
constants in the examples are standard handbook inputs.

* `restrained_bar`: `0 = σ/E + αΔT` ⟹ `σ = −EαΔT`;
* `restrained_plate`: `0 = σ(1−ν)/E + αΔT` ⟹ `σ = −EαΔT/(1−ν)`;
* `plate_profile_mean_zero`: the antiderivative of `X²/2 − 1/6` vanishes at 1;
* `rail_example`: `210e9·12e-6·40 = 100.8e6` Pa;
* `steel_plate_surface`: `2.52e6/0.7·11.1·(1/2 − 1/6) ∈ (13.3e6, 13.4e6)`;
* `glass_shock`: `50e6·0.78/(70e9·9e-6) ∈ (61.9, 62)`, borosilicate `∈ (189, 190)`;
* `bimetal`: `1.5·17.8e-6·50/1e-3 = 1.335`.
-/

namespace WikiPhysics.ThermalStress

theorem restrained_bar (σ E α dT : ℝ) (hE : E ≠ 0) (h : 0 = σ / E + α * dT) :
    σ = -(E * α * dT) := by
  have : σ / E = -(α * dT) := by linarith
  rw [div_eq_iff hE] at this; linarith

theorem restrained_plate (σ E α dT ν : ℝ) (hE : E ≠ 0) (hν : 1 - ν ≠ 0)
    (h : 0 = σ * (1 - ν) / E + α * dT) : σ = -(E * α * dT) / (1 - ν) := by
  rw [eq_div_iff hν]
  have : σ * (1 - ν) / E = -(α * dT) := by linarith
  rw [div_eq_iff hE] at this; linarith

theorem plate_profile_mean_zero : (1 : ℝ) ^ 3 / 6 - 1 / 6 = 0 := by norm_num

theorem rail_example : (210e9 : ℝ) * 12e-6 * 40 = 100.8e6 := by norm_num

theorem steel_plate_surface :
    13.3e6 < (210e9 * 12e-6 / 0.7 : ℝ) * 11.1 * (1 / 2 - 1 / 6) ∧
    (210e9 * 12e-6 / 0.7 : ℝ) * 11.1 * (1 / 2 - 1 / 6) < 13.4e6 := by
  norm_num

theorem glass_shock :
    (61.9 : ℝ) < 50e6 * 0.78 / (70e9 * 9e-6) ∧ (50e6 * 0.78 / (70e9 * 9e-6) : ℝ) < 62 ∧
    (189 : ℝ) < 50e6 * 0.8 / (64e9 * 3.3e-6) ∧ (50e6 * 0.8 / (64e9 * 3.3e-6) : ℝ) < 190 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

theorem bimetal : (1.5 : ℝ) * 17.8e-6 * 50 / 1e-3 = 1.335 := by norm_num

end WikiPhysics.ThermalStress
