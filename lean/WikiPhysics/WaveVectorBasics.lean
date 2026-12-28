import WikiPhysics.Basic

/-!
# Wave vector — וקטור גל

* `example_345`, `crest_spacings`: the wave with k = (3, 4), ω = 10.
* `inverse_square_rule`: 1/λ² = 1/λx² + 1/λy² for λ = 2π/k.
* `snell_from_conservation`; `total_reflection`: the normal component squared is −0.125 k₀² for n = 1.5 at 45°.
* `laue_to_bragg`: |k + G|² = |k|² in two dimensions gives −k·G = G²/2; `bragg`: nλ = 2 d sin θ.
* `fringes`, `cutoff`, `guide_wavenumber`, `salt`, `calcite`, `electron_density`.
* `phase_invariant`, `null_invariant`: Lorentz invariance of the phase and of ω² − k² (units with c = 1).
* `aberration`: tan α = γ v/c for v = 29.785 km/s.

**Experimental axiom, with our bar:** the period of the ripples in the STM images of Cu(111) is about 15 Å; we allow ± 1 Å (the published value is quoted
from memory, without an error bar). `ripple_within_error_bar`: π/k_F computed from the photoemission values m* = 0.41, E₀ = 0.437 eV lies inside.
-/

namespace WikiPhysics.WaveVectorBasics

noncomputable section

/-- Å -/
axiom ripple : ℝ
axiom ripple_bar : (pm 15 1).mem ripple

theorem example_345 : (3 : ℝ) ^ 2 + 4 ^ 2 = 5 ^ 2 ∧ (10 : ℝ) / 5 = 2 ∧ (2 : ℝ) < 10 / 3 := by norm_num

theorem inverse_square_rule (kx ky : ℝ) (P : ℝ) (hx : kx ≠ 0) (hy : ky ≠ 0) (hP : P ≠ 0) :
    1 / (P / kx) ^ 2 + 1 / (P / ky) ^ 2 = (kx ^ 2 + ky ^ 2) / P ^ 2 := by
  field_simp

theorem snell_from_conservation (n1 n2 s1 s2 k0 : ℝ) (hk : k0 ≠ 0) (h : n1 * k0 * s1 = n2 * k0 * s2) : n1 * s1 = n2 * s2 := by
  have : k0 * (n1 * s1 - n2 * s2) = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with h1 | h1
  · exact absurd h1 hk
  · linarith

/-- sin² 45° = 1/2 -/
theorem total_reflection : (1 : ℝ) - 1.5 ^ 2 * (1 / 2) = -0.125 ∧ (0.3535 : ℝ) ^ 2 < 0.125 ∧ (0.125 : ℝ) < 0.3536 ^ 2 := by norm_num

theorem laue_to_bragg (kx ky gx gy : ℝ) (h : (kx + gx) ^ 2 + (ky + gy) ^ 2 = kx ^ 2 + ky ^ 2) :
    -(kx * gx + ky * gy) = (gx ^ 2 + gy ^ 2) / 2 := by linear_combination -h / 2

theorem bragg (n lam d s : ℝ) (hl : lam ≠ 0) (hd : d ≠ 0) (h : 2 * Real.pi / lam * s = 2 * Real.pi * n / d / 2) : n * lam = 2 * d * s := by
  have hp := Real.pi_ne_zero
  field_simp at h
  linarith

theorem salt : (0.2731 : ℝ) < 1.5406 / 5.6402 ∧ (1.5406 : ℝ) / 5.6402 < 0.2732 := by constructor <;> norm_num

theorem calcite : (1.244 : ℝ) < (1.658 / 1.486) ^ 2 ∧ ((1.658 : ℝ) / 1.486) ^ 2 < 1.246 := by constructor <;> norm_num

/-- k_F² in Å⁻² -/
def kF2 : ℝ := 0.41 * 0.437 / 3.80998

theorem kF_value : (0.2168 : ℝ) ^ 2 < kF2 ∧ kF2 < 0.2169 ^ 2 := by unfold kF2; constructor <;> norm_num

theorem kF_sqrt : 0.2168 < Real.sqrt kF2 ∧ Real.sqrt kF2 < 0.2169 := by
  obtain ⟨a, b⟩ := kF_value
  have h0 : (0 : ℝ) ≤ kF2 := by unfold kF2; norm_num
  constructor
  · exact Real.lt_sqrt_of_sq_lt a
  · rw [Real.sqrt_lt' (by norm_num)]; exact b

theorem ripple_value : 14.48 < Real.pi / Real.sqrt kF2 ∧ Real.pi / Real.sqrt kF2 < 14.50 := by
  obtain ⟨a, b⟩ := kF_sqrt
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have h0 : 0 < Real.sqrt kF2 := by linarith
  constructor
  · rw [lt_div_iff₀ h0]; nlinarith
  · rw [div_lt_iff₀ h0]; nlinarith

theorem ripple_within_error_bar : (pm 15 1).mem (Real.pi / Real.sqrt kF2) := by
  obtain ⟨a, b⟩ := ripple_value
  dsimp only [Bar.mem, pm]; constructor <;> linarith

theorem electron_density : (0.0074 : ℝ) < kF2 / (2 * Real.pi) ∧ kF2 / (2 * Real.pi) < 0.0076 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have h0 : 0 < 2 * Real.pi := by linarith
  unfold kF2
  constructor
  · rw [lt_div_iff₀ h0]; nlinarith
  · rw [div_lt_iff₀ h0]; nlinarith

theorem phase_invariant (g v w k t x : ℝ) (hg : g ^ 2 * (1 - v ^ 2) = 1) :
    (g * (w - v * k)) * (g * (t - v * x)) - (g * (k - v * w)) * (g * (x - v * t)) = w * t - k * x := by
  linear_combination (w * t - k * x) * hg

theorem null_invariant (g v w k : ℝ) (hg : g ^ 2 * (1 - v ^ 2) = 1) :
    (g * (w - v * k)) ^ 2 - (g * (k - v * w)) ^ 2 = w ^ 2 - k ^ 2 := by linear_combination (w ^ 2 - k ^ 2) * hg

/-- fringes (μm) of two 633 nm beams crossing at 1°, with sin 0.5° ≈ 0.0087265 -/
theorem fringes : (36.2 : ℝ) < 0.633 / (2 * 0.0087265) ∧ (0.633 : ℝ) / (2 * 0.0087265) < 36.3 := by constructor <;> norm_num

/-- waveguide 22.86 mm wide: cutoff in GHz -/
theorem cutoff : (6.55 : ℝ) < 299792458 / (2 * 0.02286) / 1e9 ∧ (299792458 : ℝ) / (2 * 0.02286) / 1e9 < 6.56 := by constructor <;> norm_num

theorem guide_wavenumber : (158 : ℝ) ^ 2 < 209.58 ^ 2 - 137.43 ^ 2 ∧ (209.58 : ℝ) ^ 2 - 137.43 ^ 2 < 159 ^ 2 := by norm_num

/-- in arc seconds: 1 rad = 206264.8″; γ − 1 = 5·10⁻⁹ is negligible here -/
theorem aberration : (20.4 : ℝ) < 29785 / 299792458 * 206264.8 ∧ (29785 : ℝ) / 299792458 * 206264.8 < 20.5 := by constructor <;> norm_num

end

end WikiPhysics.WaveVectorBasics
