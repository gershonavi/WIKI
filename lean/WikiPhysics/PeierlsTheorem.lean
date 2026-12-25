import WikiPhysics.Basic

/-!
# Peierls theorem (משפט פיירלס)

**No experimental axiom**: the SSH parameters for polyacetylene were themselves
fitted to the optical gap, so comparing the computed gap with it would be a
consistency check only; the article says so.

Checks (with `L = ln(8t/Δ)`):
* `gap_at_zone_edge`: `√(t₁² + t₂² + 2t₁t₂ cos π) = |t₁ − t₂|`, and with
  `t₁,₂ = t ± 2αu`, `|t₁ − t₂| = 4α|u|`;
* `instability`: `f(Δ) = KΔ²/(8α²) − (Δ²/(2πt))(L − ½)` is negative whenever
  `L − ½ > πtK/(4α²)` (and `Δ ≠ 0`, `t > 0`) — since `L → ∞` as `Δ → 0`, a small
  distortion always lowers the energy;
* `stationary`: `KΔ/(4α²) − (Δ/(πt))(L − 1) = 0 ⟺ L = 1 + πtK/(4α²)` (for `Δ ≠ 0`);
* `ssh_numbers`: `π · 2.5 · 21/(4 · 4.1²)` between 2.452 and 2.454, and the gap
  `8 · 4.1 · 0.0397` between 1.30 and 1.31 eV.
-/

namespace WikiPhysics.PeierlsTheorem

open WikiPhysics

theorem gap_at_zone_edge (t1 t2 : ℝ) :
    Real.sqrt (t1 ^ 2 + t2 ^ 2 + 2 * t1 * t2 * Real.cos Real.pi) = |t1 - t2| := by
  rw [Real.cos_pi, show t1 ^ 2 + t2 ^ 2 + 2 * t1 * t2 * (-1) = (t1 - t2) ^ 2 by ring]
  exact Real.sqrt_sq_eq_abs _

theorem hopping_difference (t α u : ℝ) : |(t + 2 * α * u) - (t - 2 * α * u)| = 4 * |α * u| := by
  rw [show (t + 2 * α * u) - (t - 2 * α * u) = 4 * (α * u) by ring, abs_mul]; norm_num

theorem instability (K α t Δ L : ℝ) (hα : α ≠ 0) (ht : 0 < t) (hΔ : Δ ≠ 0)
    (hL : Real.pi * t * K / (4 * α ^ 2) < L - 1 / 2) :
    K * Δ ^ 2 / (8 * α ^ 2) - Δ ^ 2 / (2 * Real.pi * t) * (L - 1 / 2) < 0 := by
  have hp : 0 < Real.pi := Real.pi_pos
  have hD : 0 < Δ ^ 2 := by positivity
  have hα2 : 0 < α ^ 2 := by positivity
  have hpt : 0 < Real.pi * t := by positivity
  have key : K / (8 * α ^ 2) < (L - 1 / 2) / (2 * Real.pi * t) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    rw [div_lt_iff₀ (by positivity)] at hL
    nlinarith
  have : K * Δ ^ 2 / (8 * α ^ 2) = Δ ^ 2 * (K / (8 * α ^ 2)) := by ring
  have h2 : Δ ^ 2 / (2 * Real.pi * t) * (L - 1 / 2) = Δ ^ 2 * ((L - 1 / 2) / (2 * Real.pi * t)) := by ring
  rw [this, h2]
  nlinarith [mul_lt_mul_of_pos_left key hD]

theorem stationary (K α t Δ L : ℝ) (hα : α ≠ 0) (ht : t ≠ 0) (hΔ : Δ ≠ 0) :
    K * Δ / (4 * α ^ 2) - Δ / (Real.pi * t) * (L - 1) = 0 ↔ L = 1 + Real.pi * t * K / (4 * α ^ 2) := by
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  have hα2 : α ^ 2 ≠ 0 := pow_ne_zero 2 hα
  constructor
  · intro h
    have h1 : Δ * (K / (4 * α ^ 2) - (L - 1) / (Real.pi * t)) = 0 := by
      rw [← h]; ring
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact absurd h2 hΔ
    · have e2 : (L - 1) / (Real.pi * t) = K / (4 * α ^ 2) := by linarith
      rw [div_eq_iff (mul_ne_zero hp ht)] at e2
      have e3 : Real.pi * t * K / (4 * α ^ 2) = K / (4 * α ^ 2) * (Real.pi * t) := by ring
      linarith
  · intro h
    rw [h]; field_simp; ring

theorem ssh_numbers :
    2.452 < Real.pi * 2.5 * 21 / (4 * 4.1 ^ 2) ∧ Real.pi * 2.5 * 21 / (4 * 4.1 ^ 2) < 2.454 ∧
    (1.30:ℝ) < 8 * 4.1 * 0.0397 ∧ (8 * 4.1 * 0.0397 : ℝ) < 1.31 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  refine ⟨?_, ?_, by norm_num, by norm_num⟩
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith

end WikiPhysics.PeierlsTheorem
