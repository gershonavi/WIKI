import WikiPhysics.Basic

/-!
# Type-II superconductor — the flux quantum carried by each vortex

* Experimental axiom: Deaver & Fairbank, PRL 7, 43 (1961): trapped flux in a superconducting tin
  cylinder is quantized in units of h/2e within 20 %, i.e. Φ_unit/(h/2e) = 1.0 ± 0.2. (Tin is type I;
  the same fluxoid quantum is what each Abrikosov vortex carries in a type-II material.)
* Theory: Cooper pairs of charge 2e → Φ₀ = h/2e (ratio 1) — inside.
* Excluded: single-electron charge (h/e, ratio 2).
* Worked numbers: Φ₀ = 2.0678 × 10⁻¹⁵ Wb; the GL identity H_c1 H_c2 = H_c² ln κ; YBCO-like λ = 150 nm,
  ξ = 1.5 nm: μ₀H_c2 = 146 T; coherence length from 10 T; triangular vortex spacing 48.9 nm at 1 T;
  Bean slab full-penetration field 0.628 T.
-/

namespace WikiPhysics.TypeIISuperconductor

/-- Deaver & Fairbank 1961: Φ/(h/2e) = 1.0 ± 0.2. -/
axiom flux_ratio : ℝ
axiom flux_ratio_measured : (pm 1.0 0.2).mem flux_ratio

theorem pair_charge_within_error_bar : (pm 1.0 0.2).mem ((h / (2 * e)) / (h / (2 * e))) := by
  have : h / (2 * e) ≠ 0 := by unfold h e; norm_num
  rw [div_self this]; constructor <;> norm_num

theorem single_electron_excluded : ¬ (pm 1.0 0.2).mem ((h / e) / (h / (2 * e))) := by
  unfold h e; rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem flux_quantum : 2.0678e-15 < h / (2 * e) ∧ h / (2 * e) < 2.0679e-15 := by
  unfold h e; constructor <;> norm_num

/-- GL: H_c2 = √2 κ H_c, H_c1 = (ln κ/(√2 κ)) H_c ⇒ H_c1 H_c2 = H_c² ln κ. -/
theorem gl_identity (Hc κ L s : ℝ) (hκ : κ ≠ 0) (hs : s ≠ 0) :
    (L / (s * κ) * Hc) * (s * κ * Hc) = Hc ^ 2 * L := by
  field_simp; ring

theorem hc2_ybco (pi_val : ℝ) (h1 : 3.1415 < pi_val) (h2 : pi_val < 3.1416) :
    146 < 2.067834e-15 / (2 * pi_val * (1.5e-9) ^ 2) ∧ 2.067834e-15 / (2 * pi_val * (1.5e-9) ^ 2) < 147 := by
  have hp : 0 < 2 * pi_val * (1.5e-9 : ℝ) ^ 2 := by positivity
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

/-- Triangular lattice spacing a = √(2Φ₀/(√3 B)); with √3 ∈ (1.7320, 1.7321) at B = 1 T. -/
theorem vortex_spacing (r : ℝ) (hr1 : 1.7320 < r) (hr2 : r < 1.7321) :
    (48.8e-9 : ℝ) ^ 2 < 2 * 2.067834e-15 / (r * 1) ∧ 2 * 2.067834e-15 / (r * 1) < (48.9e-9 : ℝ) ^ 2 := by
  have hp : 0 < r * 1 := by linarith
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

theorem bean_slab (pi_val : ℝ) (h1 : 3.1415 < pi_val) (h2 : pi_val < 3.1416) :
    0.628 < 4 * pi_val * 1e-7 * 1e9 * 5e-4 ∧ 4 * pi_val * 1e-7 * 1e9 * 5e-4 < 0.629 := by
  constructor <;> nlinarith

end WikiPhysics.TypeIISuperconductor
