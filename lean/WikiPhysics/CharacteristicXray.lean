import WikiPhysics.Basic

/-!
# Characteristic X-ray (קרינת רנטגן אופיינית)

**Experimental axiom**: the copper Kα₁ energy, `8.04778 keV` (Bearden 1967 / NIST X-ray
transition database), stated with *our* bar of ±1 % — Moseley's law is a screened-Bohr
estimate and is only claimed to that accuracy (the published uncertainty is far smaller, a few
meV, and Moseley's value is **not** inside it).
Theory: Moseley `E = (3/4) Ry (Z − 1)²` with `Ry = 13.605693122990 eV` (CODATA 2022).
* `moseley_cu_within_error_bar`: for `Z = 29`, 8.0001 keV lies inside the ±1 % bar;
* `unscreened_outside_error_bar`: the unscreened Bohr value `(3/4) Ry Z²` (8.58 keV) does not;
* Moseley also lies within 1 % for iron (6.3777 vs 6.40384 keV) but not for molybdenum
  (17.153 vs 17.47934 keV), where relativistic and screening corrections grow;
* the Kα₁ : Kα₂ intensity ratio 2 : 1 is the ratio of the `2p₃/₂` and `2p₁/₂` degeneracies
  `(2j+1) = 4 : 2`;
* `λ = hc/E` for Cu Kα₁ with `hc = 12.398420 keV Å`: between 1.5405 and 1.5407 Å.
-/

namespace WikiPhysics.CharacteristicXray

open WikiPhysics

def Ry : ℝ := 13.605693122990e-3

noncomputable def moseley (Z : ℝ) : ℝ := 3 / 4 * Ry * (Z - 1) ^ 2

axiom E_CuKa1 : ℝ
noncomputable def cu_bar : Bar := ⟨8.04778 * 0.99, 8.04778 * 1.01⟩
axiom E_CuKa1_bar : cu_bar.mem E_CuKa1

theorem moseley_cu_within_error_bar : cu_bar.mem (moseley 29) := by
  simp only [cu_bar, Bar.mem, moseley, Ry]; constructor <;> norm_num

theorem unscreened_outside_error_bar : ¬ cu_bar.mem (3 / 4 * Ry * 29 ^ 2) := by
  simp only [cu_bar, Bar.mem, Ry]; norm_num

theorem moseley_fe_within_1pct : 6.40384 * 0.99 < moseley 26 ∧ moseley 26 < 6.40384 * 1.01 := by
  simp only [moseley, Ry]; constructor <;> norm_num

theorem moseley_mo_outside_1pct : moseley 42 < 17.47934 * 0.99 := by
  simp only [moseley, Ry]; norm_num

theorem ka_ratio : ((2 * (3 / 2 : ℚ) + 1) / (2 * (1 / 2) + 1)) = 2 := by norm_num

theorem cu_wavelength : (1.5405:ℝ) < 12.398420 / 8.04778 ∧ (12.398420 / 8.04778 : ℝ) < 1.5407 := by
  constructor <;> norm_num

end WikiPhysics.CharacteristicXray
