import WikiPhysics.Basic

/-!
# Magnetic surface levels (רמות משטח מגנטיות)

The metal experiments (Khaikin 1960; Nee & Prange 1967) give line positions in
gauss that depend on Fermi-surface curvature, not a single number with an error
bar. The **experimental axiom** is therefore taken from the analogue system with
the same equation (linear potential + hard wall): the quantum states of neutrons
above a mirror in the Earth's gravity (Nesvizhevsky et al. 2002, Nature 415, 297):
height of the first state `z₁ = 12.2 ± 1.9 μm` (1.8 systematic and 0.7 statistical
combined).

Theory: `z₁ = a₁ z₀`, `z₀ = (ħ²/(2 m_n² g))^{1/3}`, with the Airy zero
`a₁ ∈ [2.3381, 2.3382]`, `m_n = 1.67492750e-27 kg`, `g = 9.81 m/s²` (inputs), and
`ħ = h/2π` from the exact SI value of h.

Checks:
* `z0_bounds`: `5.86 μm < z₀ < 5.88 μm`;
* `neutron_within_error_bar`: every `a₁ z₀` lies inside the measured bar;
* `wkb_first_zero`: `(3π(3/4)/2)^{2/3}`, checked as `2.32³ < (9π/8)² < 2.33³`;
* `resonance_field`: for the 1→2 line at 10 GHz with `(a₂ − a₁) ε₀/h = 3.0674 GHz`
  at 1 G, `B = (10/3.0674)^{3/2}` gauss lies between 5.88 and 5.89
  (checked as `5.88² < (10/3.0674)³ < 5.89²`);
* `electron_scale`: `F = 1.602e-19 · 1e6 · 1e-4 = 1.602e-17 N`.
-/

namespace WikiPhysics.MagneticSurfaceLevels

open WikiPhysics

def mn : ℝ := 1.67492750e-27
def gN : ℝ := 9.81

theorem z0_bounds (z0 : ℝ) (hz : 0 < z0)
    (h3 : z0 ^ 3 = (h / (2 * Real.pi)) ^ 2 / (2 * mn ^ 2 * gN)) :
    5.86e-6 < z0 ∧ z0 < 5.88e-6 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hp : 0 < Real.pi := Real.pi_pos
  have hd : 0 < 2 * mn ^ 2 * gN := by unfold mn gN; positivity
  have hb : (h / (2 * Real.pi)) ^ 2 = h ^ 2 / (4 * Real.pi ^ 2) := by
    rw [div_pow]; ring
  have hpi2l : (3.1415:ℝ) ^ 2 < Real.pi ^ 2 := pow_lt_pow_left₀ p1 (by norm_num) (by norm_num)
  have hpi2u : Real.pi ^ 2 < (3.1416:ℝ) ^ 2 := pow_lt_pow_left₀ p2 (le_of_lt hp) (by norm_num)
  have lo : (5.86e-6:ℝ) ^ 3 < z0 ^ 3 := by
    rw [h3, hb, div_div, lt_div_iff₀ (by positivity)]
    have : (5.86e-6:ℝ) ^ 3 * (4 * 3.1416 ^ 2 * (2 * mn ^ 2 * gN)) < h ^ 2 := by
      unfold mn gN h; norm_num
    have hm : 0 < 2 * mn ^ 2 * gN := hd
    nlinarith
  have hi : z0 ^ 3 < (5.88e-6:ℝ) ^ 3 := by
    rw [h3, hb, div_div, div_lt_iff₀ (by positivity)]
    have : h ^ 2 < (5.88e-6:ℝ) ^ 3 * (4 * 3.1415 ^ 2 * (2 * mn ^ 2 * gN)) := by
      unfold mn gN h; norm_num
    have hm : 0 < 2 * mn ^ 2 * gN := hd
    nlinarith
  constructor
  · by_contra hc; push_neg at hc
    have := pow_le_pow_left₀ (le_of_lt hz) hc 3; linarith
  · by_contra hc; push_neg at hc
    have := pow_le_pow_left₀ (by norm_num) hc 3; linarith

def nesv_bar : Bar := pm 12.2e-6 1.9e-6
axiom z1_meas : ℝ
axiom z1_meas_in : nesv_bar.mem z1_meas

theorem neutron_within_error_bar (z0 a1 : ℝ) (hz : 0 < z0)
    (h3 : z0 ^ 3 = (h / (2 * Real.pi)) ^ 2 / (2 * mn ^ 2 * gN))
    (ha1 : 2.3381 ≤ a1) (ha2 : a1 ≤ 2.3382) : nesv_bar.mem (a1 * z0) := by
  obtain ⟨l, u⟩ := z0_bounds z0 hz h3
  simp only [nesv_bar, pm]
  constructor <;> nlinarith

theorem wkb_first_zero :
    (2.32:ℝ) ^ 3 < (9 * Real.pi / 8) ^ 2 ∧ (9 * Real.pi / 8) ^ 2 < (2.33:ℝ) ^ 3 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  constructor <;> nlinarith

theorem resonance_field :
    (5.88:ℝ) ^ 2 < (10 / 3.0674) ^ 3 ∧ (10 / 3.0674 : ℝ) ^ 3 < 5.89 ^ 2 := by
  constructor <;> norm_num

theorem electron_scale : (1.602e-19:ℝ) * 1e6 * 1e-4 = 1.602e-17 := by norm_num

end WikiPhysics.MagneticSurfaceLevels
