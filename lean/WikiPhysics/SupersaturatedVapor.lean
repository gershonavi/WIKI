import WikiPhysics.Basic

/-!
# Supersaturated vapour (אדים על-רוויים)

**No experimental axiom**: classical nucleation theory is checked for internal
consistency; the comparison with Wilson's expansion ratios in the article is
qualitative.

Checks:
* `critical_radius`: `ΔG(r) = −(4πr³/3v)Δμ + 4πr²σ` has `ΔG'(r*) = 0` at
  `r* = 2σv/Δμ` (polynomial identity for the derivative);
* `barrier_third`: `ΔG(r*) = (1/3)·4π r*² σ`;
* `barrier_closed_form`: `ΔG(r*) = 16πσ³v²/(3Δμ²)`;
* `radius_268K`: with `σ = 0.07636`, `v = 2.9915e-29`, `kT = 3.70014e-21`,
  `ln S = 1.4816`, `r* ∈ (8.32e-10, 8.35e-10)` m.
-/

namespace WikiPhysics.SupersaturatedVapor

noncomputable def dG (σ v Δμ r : ℝ) : ℝ := -(4 * Real.pi * r ^ 3 / (3 * v)) * Δμ + 4 * Real.pi * r ^ 2 * σ

/-- Derivative of `dG` in `r` (as a polynomial). -/
noncomputable def dG' (σ v Δμ r : ℝ) : ℝ := -(4 * Real.pi * r ^ 2 / v) * Δμ + 8 * Real.pi * r * σ

theorem critical_radius (σ v Δμ : ℝ) (hv : v ≠ 0) (hμ : Δμ ≠ 0) :
    dG' σ v Δμ (2 * σ * v / Δμ) = 0 := by
  unfold dG'; field_simp; ring

theorem barrier_third (σ v Δμ : ℝ) (hv : v ≠ 0) (hμ : Δμ ≠ 0) :
    dG σ v Δμ (2 * σ * v / Δμ) = 1 / 3 * (4 * Real.pi * (2 * σ * v / Δμ) ^ 2 * σ) := by
  unfold dG; field_simp; ring

theorem barrier_closed_form (σ v Δμ : ℝ) (hv : v ≠ 0) (hμ : Δμ ≠ 0) :
    dG σ v Δμ (2 * σ * v / Δμ) = 16 * Real.pi * σ ^ 3 * v ^ 2 / (3 * Δμ ^ 2) := by
  unfold dG; field_simp; ring

theorem radius_268K :
    (8.32e-10 : ℝ) < 2 * 0.07636 * 2.9915e-29 / (3.70014e-21 * 1.4816) ∧
    (2 * 0.07636 * 2.9915e-29 / (3.70014e-21 * 1.4816) : ℝ) < 8.35e-10 := by
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

end WikiPhysics.SupersaturatedVapor
