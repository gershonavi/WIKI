import WikiPhysics.Basic

/-!
# Base unit of measurement — the SI from its defining constants, and Planck units

Part 1 (exact, no experiment). Since 2019 the base units follow from fixed constants:
* `metre_from_c`: 1 m = (9 192 631 770 / 299 792 458) · c/Δν_Cs, i.e. c/Δν_Cs ≈ 0.0326 m;
* `kilogram_from_h`: 1 kg = c²/(h Δν_Cs) · h Δν_Cs/c², with c²/(h Δν_Cs) between
  1.4755213 × 10⁴⁰ and 1.4755215 × 10⁴⁰;
* `natural_length`: ħc/(1 GeV) between 0.19732 and 0.19733 fm (1 GeV⁻¹ in natural units).

Part 2 (experiment, propagation only). The Newtonian constant is not fixed by the SI:
CODATA 2022 gives G = 6.67430(15) × 10⁻¹¹ m³ kg⁻¹ s⁻²; the bar ± 0.00015 is CODATA's 1σ.
* `planck_length_within`: for every G in the bar, ℓ_P² = ħG/c³ lies between (1.61623 × 10⁻³⁵ m)²
  and (1.61628 × 10⁻³⁵ m)², consistent with the CODATA ℓ_P = 1.616255(18) × 10⁻³⁵ m. This only
  propagates G; it is not an independent test.
-/

namespace WikiPhysics.BaseUnit

def dnuCs : ℝ := 9192631770

theorem metre_from_c : (0.0326 : ℝ) < c / dnuCs ∧ c / dnuCs < 0.0327 := by
  unfold c dnuCs; constructor <;> norm_num

theorem kilogram_from_h : (1.4755213e40 : ℝ) < c ^ 2 / (h * dnuCs) ∧
    c ^ 2 / (h * dnuCs) < 1.4755215e40 := by
  unfold c h dnuCs; constructor <;> norm_num

theorem natural_length : (0.19732e-15 : ℝ) < h * c / (2 * Real.pi * (1e9 * e)) ∧
    h * c / (2 * Real.pi * (1e9 * e)) < 0.19733e-15 := by
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  have hp := Real.pi_pos
  unfold h c e
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

def barG : Bar := ⟨6.67430e-11 - 0.00015e-11, 6.67430e-11 + 0.00015e-11⟩
axiom G : ℝ
axiom G_codata : barG.mem G

theorem planck_length_within (g : ℝ) (hg : barG.mem g) :
    (1.61623e-35 : ℝ) ^ 2 < h * g / (2 * Real.pi * c ^ 3) ∧
    h * g / (2 * Real.pi * c ^ 3) < (1.61628e-35 : ℝ) ^ 2 := by
  obtain ⟨g1, g2⟩ := hg
  norm_num [barG] at g1 g2
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  have hp := Real.pi_pos
  unfold h c
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

end WikiPhysics.BaseUnit
