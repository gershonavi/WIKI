import WikiPhysics.Basic

/-!
# Theory of everything (תורת הכול)

Checks of the derivations and worked numbers in the article.

Exact statements:
* `planck_mass_sq`: `ħ/(m c) = G m/c²` iff `m² = ħ c/G` (for `m > 0`);
* `kaluza_radius`: `α ħ c = 4 G ħ²/(R² c²)` gives `R² = 4 (ħ G/c³)/α`;
* `critical_bosonic`, `critical_super`: `1 - (D-2)/24 = 0` iff `D = 26`, `1/2 - (D-2)/16 = 0` iff `D = 10`.
  The zero-point energies themselves (the regularised sum `-1/12`) are inputs, not derived.

Numbers:
* `planck_mass`, `planck_length`, `planck_energy`, `kk_radius_value`;
* `force_ratio`: electric over gravitational force between two protons `∈ (1.23, 1.24)·10³⁶`;
* `gravity_at_LHC`; `weak_angle`; `doubling`; `collider_size`.

`G = 6.6743e-11`, the proton mass and the W and Z masses are used as plain numbers, without their
uncertainties.

Experiment (one axiom), the "apple and Moon" unification:
* `a_moon` with `a_moon_bar`: centripetal acceleration of the Moon, `(2.72 ± 0.04)·10⁻³ m/s²`.
  The bar is **ours**: it covers the 1–2% effects neglected in the simple argument (the Moon's own mass,
  the ellipse, the Sun), not a measurement error, which is far smaller.
* `inverse_square_within_error_bar`: `9.82/(384400/6371)²` lies inside it;
* `inverse_first_power_outside`: a force falling as `1/r` would give more than 0.16 m/s², excluded.
-/

namespace WikiPhysics.TheoryOfEverything

noncomputable section

theorem planck_mass_sq (hb c0 G m : ℝ) (hc : 0 < c0) (hG : 0 < G) (hm : 0 < m) :
    hb / (m * c0) = G * m / c0 ^ 2 ↔ m ^ 2 = hb * c0 / G := by
  rw [div_eq_div_iff (mul_pos hm hc).ne' (by positivity), eq_div_iff hG.ne']
  constructor
  · intro h
    have h2 : c0 * (m ^ 2 * G) = c0 * (hb * c0) := by linear_combination -h
    exact mul_left_cancel₀ hc.ne' h2
  · intro h
    linear_combination -c0 * h

theorem kaluza_radius (al hb c0 G R0 : ℝ) (ha : 0 < al) (hh : 0 < hb) (hc : 0 < c0) (hR : 0 < R0)
    (h : al * hb * c0 = 4 * G * hb ^ 2 / (R0 ^ 2 * c0 ^ 2)) :
    R0 ^ 2 = 4 * (hb * G / c0 ^ 3) / al := by
  rw [eq_div_iff (by positivity)] at h
  rw [eq_div_iff ha.ne']
  have h2 : hb * (R0 ^ 2 * al * c0 ^ 3) = hb * (4 * G * hb) := by linear_combination h
  have h3 := mul_left_cancel₀ hh.ne' h2
  have hc3 : c0 ^ 3 ≠ 0 := by positivity
  field_simp
  linarith

theorem critical_bosonic (D : ℝ) : 1 - (D - 2) / 24 = 0 ↔ D = 26 := by
  constructor <;> intro h <;> linarith

theorem critical_super (D : ℝ) : 1 / 2 - (D - 2) / 16 = 0 ↔ D = 10 := by
  constructor <;> intro h <;> linarith

/-! ## Planck scale -/

def hbar : ℝ := 1.054571817e-34
def G0 : ℝ := 6.6743e-11
def c0 : ℝ := 299792458

def mP : ℝ := Real.sqrt (hbar * c0 / G0)
def lP : ℝ := Real.sqrt (hbar * G0 / c0 ^ 3)

theorem planck_mass : 2.17e-8 < mP ∧ mP < 2.18e-8 := by
  unfold mP hbar c0 G0
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem planck_length : 1.616e-35 < lP ∧ lP < 1.617e-35 := by
  unfold lP hbar c0 G0
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- Planck energy in GeV. -/
theorem planck_energy : 1.21e19 < mP * c0 ^ 2 / 1.602176634e-10 ∧
    mP * c0 ^ 2 / 1.602176634e-10 < 1.23e19 := by
  obtain ⟨h1, h2⟩ := planck_mass
  unfold c0
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num at h1 ⊢; linarith
  · rw [div_lt_iff₀ (by norm_num)]; norm_num at h2 ⊢; linarith

theorem kk_radius_value : 3.78e-34 < 2 * lP / Real.sqrt (1 / 137.036) ∧
    2 * lP / Real.sqrt (1 / 137.036) < 3.79e-34 := by
  obtain ⟨h1, h2⟩ := planck_length
  have a1 : 0.0854 < Real.sqrt (1 / 137.036) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have a2 : Real.sqrt (1 / 137.036) < 0.08543 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have a0 : 0 < Real.sqrt (1 / 137.036) := by linarith
  constructor
  · rw [lt_div_iff₀ a0]; norm_num at h1 a2 ⊢; linarith
  · rw [div_lt_iff₀ a0]; norm_num at h2 a1 ⊢; linarith

/-! ## Other numbers -/

theorem force_ratio :
    1.23e36 < (8.98755e9 * (1.602176634e-19) ^ 2 / (6.6743e-11 * (1.67262192e-27) ^ 2) : ℝ) ∧
    (8.98755e9 * (1.602176634e-19) ^ 2 / (6.6743e-11 * (1.67262192e-27) ^ 2) : ℝ) < 1.24e36 := by
  constructor <;> norm_num

theorem gravity_at_LHC : 1.1e-30 < (13000 / 1.2209e19 : ℝ) ^ 2 ∧ (13000 / 1.2209e19 : ℝ) ^ 2 < 1.2e-30 := by
  constructor <;> norm_num

theorem weak_angle : 0.222 < 1 - (80.4 / 91.2 : ℝ) ^ 2 ∧ 1 - (80.4 / 91.2 : ℝ) ^ 2 < 0.223 := by
  constructor <;> norm_num

theorem doubling : (1000000 : ℝ) < 2 ^ 20 ∧ (1000 : ℝ) < 2 ^ 10 := by norm_num

theorem collider_size : 2.5e16 < (1.2209e19 / 13000 * 27 : ℝ) ∧ (1.2209e19 / 13000 * 27 : ℝ) < 2.6e16 := by
  constructor <;> norm_num

/-! ## The apple and the Moon -/

/-- Centripetal acceleration of the Moon, m/s². -/
axiom a_moon : ℝ
/-- Our bar, see the header. -/
axiom a_moon_bar : (pm 2.72e-3 0.04e-3).mem a_moon

theorem moon_kinematics : 2.72e-3 < 4 * Real.pi ^ 2 * 3.844e8 / (27.32 * 86400) ^ 2 ∧
    4 * Real.pi ^ 2 * 3.844e8 / (27.32 * 86400) ^ 2 < 2.73e-3 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have p1 : 9.869 < Real.pi ^ 2 := by nlinarith
  have p2 : Real.pi ^ 2 < 9.870 := by nlinarith
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num; linarith
  · rw [div_lt_iff₀ (by norm_num)]; norm_num; linarith

def newton : ℝ := 9.82 / (384400 / 6371) ^ 2

theorem inverse_square_within_error_bar : (pm 2.72e-3 0.04e-3).mem newton := by
  unfold newton
  constructor
  · show (2.72e-3 - 0.04e-3 : ℝ) ≤ _; norm_num
  · show _ ≤ (2.72e-3 + 0.04e-3 : ℝ); norm_num

theorem inverse_first_power_outside : a_moon < 9.82 / (384400 / 6371) := by
  have h : a_moon ≤ (2.72e-3 + 0.04e-3 : ℝ) := a_moon_bar.2
  have h2 : (2.72e-3 + 0.04e-3 : ℝ) < 9.82 / (384400 / 6371) := by norm_num
  linarith

end

end WikiPhysics.TheoryOfEverything
