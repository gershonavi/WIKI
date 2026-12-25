import WikiPhysics.Basic

/-!
# Photoplastic effect (האפקט הפוטופלסטי)

**No experimental axiom.** The article's model numbers (absorption edges, the flow-stress
change produced by a light-induced increase of the activation energy for dislocation glide)
are illustrative evaluations of a thermally activated glide model, not fits to data.

Exact checks:
* `absorption_edges`: `λ = hc/E_g` with `hc = 1239.84 eV·nm`: CdS (2.42 eV) in
  (512.3, 512.4) nm, ZnS (3.54 eV) in (350.2, 350.3) nm;
* `hc_check`: `h c / e ∈ (1239.84, 1239.85)·10⁻⁹ eV·m` from the exact SI constants;
* `rate_ratio`: for `ε̇ = ε̇₀ exp(−(U − Vτ)/kT)`, raising the barrier by `ΔU` multiplies the
  strain rate by `exp(−ΔU/kT)`;
* `constant_rate_stress`: at fixed strain rate the stress must rise by `Δτ = ΔU/V`;
* `stress_example`: `ΔU = 0.05 eV`, `V = 100 b³` with `b = 0.3825 nm`: `Δτ ∈ (1.4, 1.5)` MPa.
-/

namespace WikiPhysics.PhotoplasticEffect

open WikiPhysics

theorem absorption_edges :
    (512.3:ℝ) < 1239.84 / 2.42 ∧ (1239.84:ℝ) / 2.42 < 512.4 ∧
      (350.2:ℝ) < 1239.84 / 3.54 ∧ (1239.84:ℝ) / 3.54 < 350.3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

theorem hc_check : (1239.84e-9:ℝ) < h * c / e ∧ h * c / e < 1239.85e-9 := by
  simp only [h, c, e]; constructor <;> norm_num

theorem rate_ratio (r0 U dU V τ kT : ℝ) :
    r0 * Real.exp (-(U + dU - V * τ) / kT) = r0 * Real.exp (-(U - V * τ) / kT) * Real.exp (-dU / kT) := by
  rw [mul_assoc, ← Real.exp_add]; congr 2; ring

theorem constant_rate_stress (U dU V τ τ' : ℝ) (hV : V ≠ 0) (h : U + dU - V * τ' = U - V * τ) :
    τ' - τ = dU / V := by
  rw [eq_div_iff hV]; linarith

theorem stress_example :
    (1.4e6:ℝ) < 0.05 * 1.602176634e-19 / (100 * (0.3825e-9) ^ 3) ∧
      0.05 * 1.602176634e-19 / (100 * (0.3825e-9:ℝ) ^ 3) < 1.5e6 := by
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

end WikiPhysics.PhotoplasticEffect
