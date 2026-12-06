import WikiPhysics.Basic

/-!
# Stress–energy tensor — worked numbers

* boost of dust and of a perfect fluid (c = 1): T'⁰⁰ = γ²(ρ + β²p), T'⁰¹ = γ²β(ρ + p), T'¹¹ = γ²(β²ρ + p);
* traces (signature − + + +): perfect fluid −ρ + 3p; radiation (p = ρ/3) and a plane wave: 0;
* massless travelling wave: energy density = energy flux; Klein–Gordon wave: ⟨flux⟩/⟨density⟩ = k/ω;
* sunlight at 1 au: u = S/c ≈ 4.54 μJ/m³, i.e. 4.54 μPa on an absorber;
* water at 1 atm: p/(ρc²) ≈ 1.1 × 10⁻¹⁵;
* light bending: δ = (1+γ)/2 · 4GM/(c²R☉) = 1.751″ for γ = 1. Cassini: γ = 1 + (2.1 ± 2.3) × 10⁻⁵.
  GR (all of Tμν sources gravity: γ = 1) is inside the bar; Soldner/Newton (γ = 0) and Nordström's
  scalar theory (sourced by the trace, which vanishes for light: γ = −1) are excluded.
-/

namespace WikiPhysics.StressEnergyTensor

/-- Boosting a perfect fluid along x (c = 1, γ²(1 − β²) = 1). -/
theorem boost_fluid (ρ p β g : ℝ) (hg : g ^ 2 * (1 - β ^ 2) = 1) :
    (g * g) * ρ + (g * β) * (g * β) * p = g ^ 2 * (ρ + β ^ 2 * p) ∧
    (ρ + p) * g ^ 2 - p = g ^ 2 * (ρ + β ^ 2 * p) ∧
    (ρ + p) * g ^ 2 * β ^ 2 + p = g ^ 2 * (β ^ 2 * ρ + p) := by
  refine ⟨by ring, ?_, ?_⟩
  · have : p = p * (g ^ 2 * (1 - β ^ 2)) := by rw [hg]; ring
    linear_combination (-p) * hg
  · linear_combination p * hg

/-- Trace of a perfect fluid at rest: −ρ + 3p; radiation p = ρ/3 has zero trace. -/
theorem trace_fluid (ρ p : ℝ) : -ρ + p + p + p = -ρ + 3 * p := by ring
theorem trace_radiation (ρ : ℝ) : -ρ + 3 * (ρ / 3) = 0 := by ring

/-- Plane wave along x: T⁰⁰ = T⁰¹ = T¹¹ = u, mixed trace −u + u = 0. -/
theorem trace_plane_wave (u : ℝ) : -u + u + 0 + 0 = 0 := by ring

/-- Massless travelling wave φ = A cos(k(x − t)): φ̇ = Ak sin θ, φ' = −Ak sin θ, so
density ½(φ̇² + φ'²) equals flux −φ̇φ'. -/
theorem massless_density_eq_flux (A k s : ℝ) :
    (1/2 : ℝ) * ((A * k * s) ^ 2 + (-(A * k * s)) ^ 2) = -((A * k * s) * (-(A * k * s))) := by ring

/-- Klein–Gordon averages (⟨sin²⟩ = ⟨cos²⟩ = ½): ⟨density⟩ = A²(ω²+k²+m²)/4 = A²ω²/2 when ω² = k² + m²,
and ⟨flux⟩ = A²ωk/2, so flux = (k/ω)·density. -/
theorem kg_average (A k m w : ℝ) (hw : w ^ 2 = k ^ 2 + m ^ 2) (hw0 : w ≠ 0) :
    A ^ 2 * (w ^ 2 + k ^ 2 + m ^ 2) / 4 = A ^ 2 * w ^ 2 / 2 ∧
    A ^ 2 * w * k / 2 = (k / w) * (A ^ 2 * w ^ 2 / 2) := by
  constructor
  · rw [hw]; ring
  · field_simp; ring

/-- Sunlight: 1361 W/m² ÷ c ∈ (4.539, 4.540) μJ/m³. -/
theorem sunlight : (4.539e-6 : ℝ) < 1361 / c ∧ 1361 / c < 4.540e-6 := by
  unfold c; constructor <;> norm_num

/-- Water: p/(ρc²) = 101325/(1000 c²) ∈ (1.12, 1.13) × 10⁻¹⁵. -/
theorem water_pressure_ratio : (1.12e-15 : ℝ) < 101325 / (1000 * c ^ 2) ∧ 101325 / (1000 * c ^ 2) < 1.13e-15 := by
  unfold c; constructor <;> norm_num

/-- Grazing deflection 4GM☉/(c²R☉) in arcseconds: ∈ (1.751, 1.752). -/
theorem deflection_GR : (1.751 : ℝ) < 4 * 1.32712440018e20 / (c ^ 2 * 6.957e8) * 206264.806 ∧
    4 * 1.32712440018e20 / (c ^ 2 * 6.957e8) * 206264.806 < (1.752 : ℝ) := by
  unfold c; constructor <;> norm_num

/-- Cassini (Bertotti, Iess & Tortora 2003): γ = 1 + (2.1 ± 2.3) × 10⁻⁵. -/
axiom gamma_exp : ℝ
axiom gamma_measured : (pm 1.000021 0.000023).mem gamma_exp

theorem GR_within_error_bar : (pm 1.000021 0.000023).mem 1 := by
  constructor <;> norm_num

theorem newtonian_excluded : ¬ (pm 1.000021 0.000023).mem 0 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem nordstrom_excluded : ¬ (pm 1.000021 0.000023).mem (-1) := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

end WikiPhysics.StressEnergyTensor
