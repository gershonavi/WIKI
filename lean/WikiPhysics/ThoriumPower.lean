import WikiPhysics.Basic

/-!
# Thorium-based nuclear power — proof of breeding at Shippingport

* Experimental axiom: Light Water Breeder Reactor, Shippingport (1977–1982): the fissile inventory
  increased by 1.39 % ± 0.14 % (end-of-life 507.98 kg vs beginning-of-life 501.02 kg; OSTI 5561162),
  i.e. end/start ratio 1.0139 ± 0.0014.
* Theory: with η(U-233, thermal) = ν/(1+α) = 2.295 > 2 a thermal Th/U-233 core can convert more Th-232
  than the U-233 it destroys. The reported inventories (507.98/501.02 = 1.01389) are inside the bar.
* Excluded: a converter with no net gain (ratio 1) and a core that only burns its loading
  (energy-based estimate: ~325 kg destroyed, ratio 0.35).
* Worked numbers: η of U-233, U-235, Pu-239; fissions from 29,047 full-power hours at 237 MW(th);
  energy per kilogram fissioned (~958 MW·d); Pa-233 decay after shutdown; crustal abundance ratio.
-/

namespace WikiPhysics.ThoriumPower

/-- LWBR proof of breeding: end/start fissile ratio 1.0139 ± 0.0014. -/
axiom lwbr_ratio : ℝ
axiom lwbr_measured : (pm 1.0139 0.0014).mem lwbr_ratio

theorem inventories_within_error_bar : (pm 1.0139 0.0014).mem (507.98 / 501.02) := by
  constructor <;> norm_num

theorem converter_excluded : ¬ (pm 1.0139 0.0014).mem 1 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

/-- Energy → fissions: 0.237 GW × 29,047 h at 200 MeV per fission. -/
noncomputable def fissions : ℝ := 0.237e9 * (29047 * 3600) / (200e6 * e)

theorem fissions_bounds : 7.73e26 < fissions ∧ fissions < 7.74e26 := by
  unfold fissions e; constructor <;> norm_num

theorem fissioned_mass : 299 < 7.734e26 / NA * 233.04 / 1000 ∧ 7.734e26 / NA * 233.04 / 1000 < 300 := by
  unfold NA; constructor <;> norm_num

theorem burn_only_excluded : ¬ (pm 1.0139 0.0014).mem ((501.02 - 299.3 * (1 + 0.0857)) / 501.02) := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem eta_values :
    (2.29 : ℝ) < 2.492 / (1 + 45.5 / 531.2) ∧ (2.492 : ℝ) / (1 + 45.5 / 531.2) < 2.30 ∧
    (2.08 : ℝ) < 2.437 / (1 + 98.8 / 582.6) ∧ (2.437 : ℝ) / (1 + 98.8 / 582.6) < 2.09 ∧
    (2.11 : ℝ) < 2.874 / (1 + 270.3 / 747.4) ∧ (2.874 : ℝ) / (1 + 270.3 / 747.4) < 2.12 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Breeding needs η − 1 > 1: one neutron to continue the chain, at least one to convert. -/
theorem breeding_margin : (2.492 : ℝ) / (1 + 45.5 / 531.2) - 2 > 0.29 := by norm_num

theorem energy_per_kg : 958 < 200e6 * e * NA / 0.23304 / 86400 / 1e6 ∧
    200e6 * e * NA / 0.23304 / 86400 / 1e6 < 959 := by
  unfold e NA; constructor <;> norm_num

/-- After shutdown, 3 half-lives of Pa-233 (81 days) leave 1/8: 87.5 % has become U-233. -/
theorem pa_decay : 1 - (1 / 2 : ℝ) ^ 3 = 0.875 := by norm_num

theorem abundance_ratio : (3.5 : ℝ) < 9.6 / 2.7 ∧ (9.6 : ℝ) / 2.7 < 3.6 := by
  constructor <;> norm_num

end WikiPhysics.ThoriumPower
