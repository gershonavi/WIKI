import WikiPhysics.Basic

/-!
# Breit–Wheeler process (תהליך בריט–וילר)

**No experimental axiom**: the observations (E-144 in 1997, nonlinear; STAR in
2021, quasi-real photons) are compared with QED distributions, not with a
single number from the lowest-order formula with an error bar.

Checks:
* `invariant_mass`: for photons `s = 2E₁E₂(1 − cos θ)` from
  `(E₁ + E₂)² − (p⃗₁ + p⃗₂)² ` with `|p⃗ᵢ| = Eᵢ` (in a plane, components written out);
* `threshold_headon`: at `θ = π`, `s ≥ (2m)²` iff `E₁E₂ ≥ m²`;
* `sigma_at_threshold`: the cross-section bracket vanishes at `β = 0`;
* `sigma_max`: with `ℓ = log(17/3)` taken as an input in `[1.7346, 1.7347]`,
  `σ/(π r_e²)` at `β = 0.7` lies between 0.681 and 0.683;
* `peak_energy`: `1/(1 − 0.7²) = 100/51`, so `s/(2m)² ≈ 1.96`;
* `tev_threshold`: `(0.51099895e6)²/1e12` lies between 0.2611 and 0.2612 eV,
  and `1.2398/0.2611` lies between 4.748 and 4.749 μm;
* `cmb_threshold`: `(0.51099895e6)²/6.34e-4` lies between 4.11e14 and 4.12e14 eV.
-/

namespace WikiPhysics.BreitWheeler

open WikiPhysics

theorem invariant_mass (E1 E2 θ : ℝ) :
    (E1 + E2) ^ 2 - ((E1 + E2 * Real.cos θ) ^ 2 + (E2 * Real.sin θ) ^ 2) =
      2 * E1 * E2 * (1 - Real.cos θ) := by
  linear_combination (-E2 ^ 2) * Real.sin_sq_add_cos_sq θ

theorem threshold_headon (E1 E2 m : ℝ) :
    (2 * m) ^ 2 ≤ 2 * E1 * E2 * (1 - Real.cos Real.pi) ↔ m ^ 2 ≤ E1 * E2 := by
  rw [Real.cos_pi]
  constructor <;> intro h <;> nlinarith

theorem sigma_at_threshold :
    (1 - (0:ℝ) ^ 2) / 2 * ((3 - (0:ℝ) ^ 4) * Real.log ((1 + 0) / (1 - 0)) - 2 * 0 * (2 - 0 ^ 2)) = 0 := by
  simp

theorem sigma_max (ℓ : ℝ) (h1 : 1.7346 ≤ ℓ) (h2 : ℓ ≤ 1.7347) :
    0.681 < (1 - 0.7 ^ 2) / 2 * ((3 - 0.7 ^ 4) * ℓ - 2 * 0.7 * (2 - 0.7 ^ 2)) ∧
    (1 - 0.7 ^ 2) / 2 * ((3 - 0.7 ^ 4) * ℓ - 2 * 0.7 * (2 - 0.7 ^ 2)) < 0.683 := by
  constructor <;> nlinarith

theorem peak_energy : (1:ℝ) / (1 - 0.7 ^ 2) = 100 / 51 := by norm_num

theorem tev_threshold :
    0.2611 < (0.51099895e6:ℝ) ^ 2 / 1e12 ∧ (0.51099895e6:ℝ) ^ 2 / 1e12 < 0.2612 ∧
    4.748 < (1.2398:ℝ) / 0.2611 ∧ (1.2398:ℝ) / 0.2611 < 4.749 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem cmb_threshold :
    4.11e14 < (0.51099895e6:ℝ) ^ 2 / 6.34e-4 ∧ (0.51099895e6:ℝ) ^ 2 / 6.34e-4 < 4.12e14 := by
  constructor <;> norm_num

end WikiPhysics.BreitWheeler
