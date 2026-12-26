import WikiPhysics.Basic

/-!
# Electron theory of metals (התורה האלקטרונית של המתכות)

No new experimental axiom; the CODATA `m_e` bar is used; `ε₀ = 8.8541878188 × 10⁻¹²` and the
sodium electron density 2.65 × 10²⁸ m⁻³ are input numbers.

Exact checks:
* Sommerfeld Lorenz number `(π²/3)(k_B/e)²` is between 2.442 × 10⁻⁸ and 2.444 × 10⁻⁸ W Ω K⁻²;
  Drude's classical value `(3/2)(k_B/e)²` is between 1.11 × 10⁻⁸ and 1.12 × 10⁻⁸;
* the ratio of the two is exactly `(π²/3)/(3/2) = 2π²/9 ≈ 2.19`;
* Richardson constant `4π m_e e k_B²/h³` between 1.2016 × 10⁶ and 1.2018 × 10⁶ A m⁻² K⁻²;
* free-electron thermopower `(π²/2)(k_B/e)(k_BT/E_F)` for sodium at 300 K (E_F = 3.24 eV) is
  between 3.39 and 3.40 µV/K in magnitude.
-/

namespace WikiPhysics.ElectronTheoryMetals

open WikiPhysics Real

theorem lorenz_sommerfeld :
    2.442e-8 < π ^ 2 / 3 * (kB / e) ^ 2 ∧ π ^ 2 / 3 * (kB / e) ^ 2 < 2.444e-8 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have p2a : (3.1415 : ℝ) ^ 2 < π ^ 2 := by nlinarith
  have p2b : π ^ 2 < (3.1416 : ℝ) ^ 2 := by nlinarith
  have hk : (kB / e) ^ 2 = (1.380649e-23 / 1.602176634e-19) ^ 2 := by unfold kB e; rfl
  rw [hk]
  constructor <;> nlinarith

theorem lorenz_drude :
    1.11e-8 < 3 / 2 * (kB / e) ^ 2 ∧ 3 / 2 * (kB / e) ^ 2 < 1.12e-8 := by
  unfold kB e; constructor <;> norm_num

theorem ratio (x : ℝ) (hx : x ≠ 0) : (π ^ 2 / 3 * x) / (3 / 2 * x) = 2 * π ^ 2 / 9 := by
  field_simp <;> ring

theorem richardson :
    1.2016e6 * h ^ 3 < 4 * π * m_e * e * kB ^ 2 ∧ 4 * π * m_e * e * kB ^ 2 < 1.2018e6 * h ^ 3 := by
  obtain ⟨m1, m2⟩ := m_e_bar
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have hm := m_e_pos
  have hp := Real.pi_pos
  unfold h e kB
  constructor <;> nlinarith [mul_pos hp hm]

theorem sodium_thermopower :
    3.39e-6 * (2 * e * (3.24 * e)) < π ^ 2 * kB * (kB * 300) ∧
      π ^ 2 * kB * (kB * 300) < 3.40e-6 * (2 * e * (3.24 * e)) := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have p2a : (3.1415 : ℝ) ^ 2 < π ^ 2 := by nlinarith
  have p2b : π ^ 2 < (3.1416 : ℝ) ^ 2 := by nlinarith
  unfold kB e
  constructor <;> nlinarith

end WikiPhysics.ElectronTheoryMetals
