import WikiPhysics.Basic

/-!
# Antibubble — thin-shell buoyancy, sinking with sugar, Laplace pressure, total internal reflection

* Experimental axiom: refractive index of water at 589 nm and 20 °C, n = 1.3330 ± 0.0001.
* Propagated: the critical angle for total internal reflection from water onto the air film,
  sin θ_c = 1/n, lies in [0.75012, 0.75024] (θ_c ≈ 48.6°). Propagation only: nothing about
  antibubbles is tested here.
* Theory (algebra): the air fraction of a shell of thickness t around a drop of radius R,
  (R³ − (R − t)³)/R³ = 3t/R − 3t²/R² + t³/R³ (≈ 3t/R); the worked numbers 0.3 % for
  t = 1 µm, R = 1 mm; the sucrose excess needed to sink; the Laplace pressure 2γ/R.
-/

namespace WikiPhysics.Antibubble

def waterIndex : Bar := ⟨1.3330 - 0.0001, 1.3330 + 0.0001⟩

axiom nWater : ℝ
axiom nWater_measured : waterIndex.mem nWater

theorem critical_sine (n : ℝ) (hn : waterIndex.mem n) :
    (0.75012 : ℝ) ≤ 1 / n ∧ 1 / n ≤ (0.75024 : ℝ) := by
  obtain ⟨h1, h2⟩ := hn
  have h1' : (1.3330 - 0.0001 : ℝ) ≤ n := h1
  have h2' : n ≤ (1.3330 + 0.0001 : ℝ) := h2
  have hpos : (0 : ℝ) < n := by linarith
  constructor
  · rw [le_div_iff₀ hpos]; nlinarith
  · rw [div_le_iff₀ hpos]; nlinarith

/-- Exact air fraction of a spherical shell. -/
theorem shell_fraction (R t : ℝ) (hR : R ≠ 0) :
    (R^3 - (R - t)^3) / R^3 = 3 * t / R - 3 * t^2 / R^2 + t^3 / R^3 := by
  field_simp; ring

/-- t = 1 µm, R = 1 mm: 3t/R = 0.003, and the exact fraction differs by less than 10⁻⁵. -/
theorem worked_fraction :
    (3 : ℝ) * 1e-6 / 1e-3 = 0.003 ∧
    |((1e-3 : ℝ)^3 - (1e-3 - 1e-6)^3) / (1e-3)^3 - 0.003| < 1e-5 := by
  constructor
  · norm_num
  · rw [abs_lt]; constructor <;> norm_num

/-- Sucrose raises water density by about 0.39 % per 1 % (w/w); to overcome 0.3 %, about 0.77 % sugar. -/
theorem sugar_needed : (0.75 : ℝ) ≤ 0.3 / 0.39 ∧ 0.3 / 0.39 ≤ (0.78 : ℝ) := by
  constructor <;> norm_num

/-- Laplace pressure jump at one interface: 2γ/R = 60 Pa for γ = 0.030 N/m, R = 1 mm. -/
theorem laplace : 2 * (0.030 : ℝ) / 1e-3 = 60 := by norm_num

end WikiPhysics.Antibubble
