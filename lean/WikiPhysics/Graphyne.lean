import WikiPhysics.Basic

/-!
# Graphyne

Checks for the Hebrew article "גרפין":

* the honeycomb structure factor vanishes at the Dirac point: `1 + 2 cos(2π/3) = 0`, i.e.
  `1 + ω + ω² = 0`; the Fermi velocity `v_F = 3ta/(2ħ)` for `t = 2.7 eV`, `a = 1.42 Å` is
  between 8.7 and 8.8 × 10⁵ m/s (about c/340);
* γ-graphyne-n has `6 + 6n` atoms per cell; the sp fraction is 1/2 for graphyne and 2/3 for
  graphdiyne;
* areal atom density of γ-graphyne relative to graphene: `(12/a_γ²)/(2/a_g²)` between 0.77 and
  0.78 (both hexagonal cells, `a_γ = 6.86 Å`, `a_g = 2.46 Å`);
* the measured gap of multilayer γ-graphyne, 0.48 ± 0.05 eV (an axiom with an error bar),
  corresponds to photons of 2.3–2.9 µm: near infrared.
-/

namespace WikiPhysics.Graphyne

open WikiPhysics

theorem cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
  have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num

/-- At the K point the three phase factors `1, e^{2πi/3}, e^{−2πi/3}` add to zero. -/
theorem dirac_point : 1 + 2 * Real.cos (2 * Real.pi / 3) = 0 := by
  rw [cos_two_pi_div_three]; norm_num

/-- Reduced Planck constant `ħ = h/2π` bounds. -/
theorem fermi_velocity :
    8.7e5 < 3 * (2.7 * e) * 1.42e-10 / (2 * (h / (2 * Real.pi))) ∧
    3 * (2.7 * e) * 1.42e-10 / (2 * (h / (2 * Real.pi))) < 8.8e5 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have e1 : 3 * (2.7 * e) * 1.42e-10 / (2 * (h / (2 * Real.pi))) =
      (3 * (2.7 * e) * 1.42e-10 / h) * Real.pi := by
    unfold h; field_simp <;> ring
  rw [e1]
  unfold e h
  constructor <;> nlinarith

theorem atoms_per_cell (n : ℕ) : 6 + 6 * n = 6 * (n + 1) := by ring

theorem sp_fractions : (6 : ℚ) / 12 = 1 / 2 ∧ (12 : ℚ) / 18 = 2 / 3 := by norm_num

theorem areal_density : (0.77 : ℝ) < (12 / 6.86 ^ 2) / (2 / 2.46 ^ 2) ∧
    (12 / 6.86 ^ 2) / (2 / 2.46 ^ 2) < (0.78 : ℝ) := by norm_num

/-- Band gap of multilayer γ-graphyne (Desyatkin et al. 2022), eV. -/
axiom gap : ℝ
axiom gap_bar : (pm 0.48 0.05).mem gap

/-- `λ = hc/(E e)` for `E` in [0.43, 0.53] eV lies in [2.3, 2.9] µm. -/
theorem gap_wavelength : 2.3e-6 < h * c / (0.53 * e) ∧ h * c / (0.43 * e) < 2.9e-6 := by
  unfold h c e; norm_num

end WikiPhysics.Graphyne
