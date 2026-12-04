import WikiPhysics.Basic

/-!
# מטען יסודי (Elementary charge)
-/

namespace WikiPhysics.ElementaryCharge
open WikiPhysics

/-! ## Quark charges add up to integers -/

def q_up : ℚ := 2 / 3
def q_down : ℚ := -1 / 3

/-- proton = uud has charge +1. -/
theorem proton_charge : q_up + q_up + q_down = 1 := by unfold q_up q_down; norm_num
/-- neutron = udd has charge 0. -/
theorem neutron_charge : q_up + q_down + q_down = 0 := by unfold q_up q_down; norm_num

/-! ## Faraday constant F = e N_A (exact since 2019) -/

theorem faraday : e * NA = 96485.3321233100184 := by unfold e NA; norm_num

/-- One coulomb is about 6.2415 × 10¹⁸ elementary charges. -/
theorem charges_per_coulomb : 6.2415e18 < 1 / e ∧ 1 / e < 6.2416e18 := by
  unfold e; constructor <;> norm_num

/-! ## Josephson and von Klitzing constants give e -/

/-- With K_J = 2e/h and R_K = h/e², e = 2 / (K_J R_K). -/
theorem e_from_KJ_RK (q hh : ℝ) (hq : q ≠ 0) (hh0 : hh ≠ 0) :
    2 / ((2 * q / hh) * (hh / q ^ 2)) = q := by
  field_simp
  ring

/-! ## Historical measurements as axioms with error bars

1 esu (statcoulomb) = 1 / (10 c) C exactly, with c in m/s. -/

/-- Conversion from esu to coulomb. -/
noncomputable def esu : ℝ := 1 / (10 * c)

/-- Millikan (1917): e = (4.774 ± 0.005) × 10⁻¹⁰ esu. -/
axiom e_millikan : ℝ
axiom e_millikan_bar : (pm 4.774e-10 0.005e-10).mem e_millikan

/-- The modern value lies *outside* Millikan's error bar (his air-viscosity value was too
low); the deviation is about 0.6 %. -/
theorem modern_outside_millikan_bar : ¬ (pm 4.774e-10 0.005e-10).mem (e / esu) := by
  unfold e esu c
  norm_num

theorem millikan_deviation_below_one_percent :
    |e_millikan * esu - e| / e < 0.01 := by
  obtain ⟨h1, h2⟩ := e_millikan_bar
  have he : (0:ℝ) < e := by unfold e; norm_num
  rw [div_lt_iff₀ he, abs_lt]
  unfold esu c e at *
  constructor <;> nlinarith

/-- Planck (1901): 4.69 × 10⁻¹⁰ esu, within 3 % of the modern value. -/
theorem planck_within_three_percent : |4.69e-10 * esu - e| / e < 0.03 := by
  unfold esu c e
  rw [abs_of_neg (by norm_num)]
  norm_num

end WikiPhysics.ElementaryCharge
