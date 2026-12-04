import WikiPhysics.Basic

/-!
# תכונה פיזיקלית (Physical property)

Extensive quantities add; intensive quantities of a mixture are averages.
-/

namespace WikiPhysics.PhysicalProperty

/-- Joining two samples: mass and volume (extensive) add, and the density (intensive)
of the combination lies between the two densities. -/
theorem mixture_density_between (ρ₁ ρ₂ V₁ V₂ : ℝ) (h1 : 0 < V₁) (h2 : 0 < V₂)
    (hρ : ρ₁ ≤ ρ₂) :
    ρ₁ ≤ (ρ₁ * V₁ + ρ₂ * V₂) / (V₁ + V₂) ∧ (ρ₁ * V₁ + ρ₂ * V₂) / (V₁ + V₂) ≤ ρ₂ := by
  have hV : 0 < V₁ + V₂ := by linarith
  constructor
  · rw [le_div_iff₀ hV]; nlinarith
  · rw [div_le_iff₀ hV]; nlinarith

/-- Density is not additive: two litres of water (1 kg/L each) do not have density 2 kg/L. -/
theorem density_not_additive : ((1 : ℝ) * 1 + 1 * 1) / (1 + 1) ≠ 1 + 1 := by norm_num

end WikiPhysics.PhysicalProperty
