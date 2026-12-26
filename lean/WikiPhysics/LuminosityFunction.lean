import WikiPhysics.Basic

/-!
# Luminosity function (פונקציית הנהרה (אסטרונומיה))

**No experimental axiom.** The Schechter parameters vary between surveys and bands, and
the article uses them only as a functional form; the numbers are illustrative. Proved here:
* `gamma_recursion`: `Γ(α + 2) = (α + 1) Γ(α + 1)` for `α ≠ −1` (from `Real.Gamma_add_one`),
  the identity used to relate the luminosity density `φ* L* Γ(α+2)` to the number integral;
* `malmquist_square`: completing the square,
  `−(M − M₀)²/(2σ²) − kM = −(M − M₀ + kσ²)²/(2σ²) + (k²σ²/2 − k M₀)`, so the selected
  distribution is centred at `M₀ − kσ²` (with `k = 0.6 ln 10`);
* the numbers: the 1/V_max weight ratio `(108/3.98)³` lies between 19 900 and 20 100, and
  the Malmquist shift for σ = 0.5 with k = 1.382 is 0.3455 mag.
-/

namespace WikiPhysics.LuminosityFunction

theorem gamma_recursion (α : ℝ) (h : α + 1 ≠ 0) :
    Real.Gamma (α + 2) = (α + 1) * Real.Gamma (α + 1) := by
  have := Real.Gamma_add_one h
  rw [show α + 2 = α + 1 + 1 by ring]
  exact this

theorem malmquist_square (M M0 σ k : ℝ) (hσ : σ ≠ 0) :
    -(M - M0) ^ 2 / (2 * σ ^ 2) - k * M
      = -(M - M0 + k * σ ^ 2) ^ 2 / (2 * σ ^ 2) + (k ^ 2 * σ ^ 2 / 2 - k * M0) := by
  first
  | (field_simp; ring)
  | field_simp

theorem vmax_ratio : (19900:ℝ) < (108 / 3.98) ^ 3 ∧ (108 / 3.98 : ℝ) ^ 3 < 20100 := by
  constructor <;> norm_num

theorem malmquist_shift : (1.382:ℝ) * 0.5 ^ 2 = 0.3455 := by norm_num

end WikiPhysics.LuminosityFunction
