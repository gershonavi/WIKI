import WikiPhysics.Basic

/-!
# Orotron (אורוטרון)

**No experimental axiom.** The article describes the operating principle and a design
example (100 GHz, 2 kV); there is no single measured number for the theory to reproduce.
Proved here:
* synchronism: `ω = k v` with `k = 2π/d` and `λ = 2πc/ω` gives `λ = d/β` (β = v/c);
* the evanescent decay constant at synchronism: `k² − ω²/c² = (ω/(βγc))²` when
  `k = ω/v`, `γ² = 1/(1 − β²)`;
* the numbers of the example: for 2 kV, `β = √(1 − 1/γ²)` with `γ = 1 + 2/510.99895`
  lies between 0.0882 and 0.0883, so the grating period `β · 3.00 mm` lies between 0.2646
  and 0.2649 mm, and the decay depth `βγλ/(2π)` between 0.0422 and 0.0424 mm.
-/

namespace WikiPhysics.Orotron

theorem synchronism (ω v d c : ℝ) (hω : ω ≠ 0) (hv : v ≠ 0) (hd : d ≠ 0) (hc : c ≠ 0)
    (hsync : ω = 2 * Real.pi / d * v) :
    2 * Real.pi * c / ω = d / (v / c) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [hsync]
  first
  | (field_simp; ring)
  | field_simp

theorem decay_constant (ω v c : ℝ) (hv : v ≠ 0) (hc : c ≠ 0) (hlt : v ^ 2 ≠ c ^ 2) :
    (ω / v) ^ 2 - ω ^ 2 / c ^ 2 = (ω / ((v / c) * c)) ^ 2 * (1 - (v / c) ^ 2) := by
  first
  | (field_simp; ring)
  | field_simp

noncomputable def gam : ℝ := 1 + 2 / 510.99895
noncomputable def beta2kV : ℝ := Real.sqrt (1 - 1 / gam ^ 2)

theorem beta_bounds : 0.0882 < beta2kV ∧ beta2kV < 0.0883 := by
  unfold beta2kV gam
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem grating_period : 0.2646 < beta2kV * 3.00 ∧ beta2kV * 3.00 < 0.2649 := by
  obtain ⟨h1, h2⟩ := beta_bounds
  constructor <;> linarith

theorem decay_depth :
    0.0422 < beta2kV * gam * 3.00 / (2 * Real.pi) ∧ beta2kV * gam * 3.00 / (2 * Real.pi) < 0.0424 := by
  obtain ⟨h1, h2⟩ := beta_bounds
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hg : gam = 1 + 2 / 510.99895 := rfl
  have hg1 : (1.0039:ℝ) < gam := by rw [hg]; norm_num
  have hg2 : gam < (1.004:ℝ) := by rw [hg]; norm_num
  have hpos : (0:ℝ) < 2 * Real.pi := by positivity
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

end WikiPhysics.Orotron
