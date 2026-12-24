import WikiPhysics.Basic

/-!
# Atmospheric optics — Rayleigh colour ratio, horizon air mass, halo and rainbow conditions

* Experimental axioms:
  - relative air mass at the horizon, Kasten & Young (1989): 37.92, with *our* bar ± 1.5
    (illustrative: the tabulated value includes refraction, which the model below ignores);
  - refractive index of ice at 589 nm: 1.3090 ± 0.0010;
  - refractive index of water at 589 nm: 1.3330 ± 0.0010.
* Theory (definitions):
  - Rayleigh ratio (700/450)^4 of scattered intensity, blue 450 nm vs red 700 nm;
  - homogeneous spherical atmosphere: X_horizon² = 2R/H + 1, R = 6371 km, H = 8.434 km;
  - 22° halo: at minimum deviation through a 60° prism, sin((D+60°)/2) = n/2;
  - Descartes rainbow condition cos²θᵢ = (n²−1)/(k²+2k) for k internal reflections.
* `horizon_within`: the model value √(2R/H+1) ≈ 38.9 lies in our bar (a weak check).
* `naive_ten_excluded`: a horizon air mass of 10 is outside the bar.
* The rest is propagation of the index bars only.
-/

namespace WikiPhysics.AtmosphericOptics

noncomputable def rayleighRatio : ℝ := (700 / 450 : ℝ) ^ 4

theorem rayleigh_ratio_bounds : (5.85 : ℝ) ≤ rayleighRatio ∧ rayleighRatio ≤ 5.86 := by
  unfold rayleighRatio; constructor <;> norm_num

def airmassHorizon : Bar := ⟨37.92 - 1.5, 37.92 + 1.5⟩
axiom Xh : ℝ
axiom Xh_measured : airmassHorizon.mem Xh

/-- Square of the horizon air mass in the homogeneous spherical-shell model. -/
noncomputable def shellSq : ℝ := 2 * 6371 / 8.434 + 1

theorem shell_sq_bounds : (1511 : ℝ) ≤ shellSq ∧ shellSq ≤ 1513 := by
  unfold shellSq; constructor <;> norm_num

/-- The model value √shellSq ≈ 38.88 lies inside our bar [36.42, 39.42]. -/
theorem horizon_within : airmassHorizon.mem (Real.sqrt shellSq) := by
  obtain ⟨h1, h2⟩ := shell_sq_bounds
  have hs : (0 : ℝ) ≤ Real.sqrt shellSq := Real.sqrt_nonneg _
  have hsq : Real.sqrt shellSq ^ 2 = shellSq := Real.sq_sqrt (by linarith)
  constructor
  · show (37.92 - 1.5 : ℝ) ≤ Real.sqrt shellSq; nlinarith
  · show Real.sqrt shellSq ≤ 37.92 + 1.5; nlinarith

theorem naive_ten_excluded : ¬ airmassHorizon.mem 10 := by
  rintro ⟨h1, -⟩; norm_num [airmassHorizon] at h1

def nIce : Bar := ⟨1.3090 - 0.0010, 1.3090 + 0.0010⟩
def nWater : Bar := ⟨1.3330 - 0.0010, 1.3330 + 0.0010⟩
axiom n_ice : ℝ
axiom n_ice_measured : nIce.mem n_ice
axiom n_water : ℝ
axiom n_water_measured : nWater.mem n_water

/-- 22° halo: sin((D+60°)/2) = n/2 lies in [0.654, 0.655]. -/
theorem halo_sine_within (n : ℝ) (h : nIce.mem n) : (0.654 : ℝ) ≤ n / 2 ∧ n / 2 ≤ 0.655 := by
  obtain ⟨h1, h2⟩ := h
  have h1' : (1.3090 - 0.0010 : ℝ) ≤ n := h1
  have h2' : n ≤ (1.3090 + 0.0010 : ℝ) := h2
  constructor <;> linarith

/-- A 60° ice prism has a minimum-deviation ray (n·sin 30° < 1). -/
theorem halo_exists (n : ℝ) (h : nIce.mem n) : n / 2 < 1 := by
  have := (halo_sine_within n h).2; linarith

/-- Primary rainbow (k = 1): cos²θᵢ = (n² − 1)/3 ∈ [0.2580, 0.2599]. -/
theorem primary_descartes (n : ℝ) (h : nWater.mem n) :
    (0.2580 : ℝ) ≤ (n ^ 2 - 1) / 3 ∧ (n ^ 2 - 1) / 3 ≤ 0.2599 := by
  obtain ⟨h1, h2⟩ := h
  have h1' : (1.3330 - 0.0010 : ℝ) ≤ n := h1
  have h2' : n ≤ (1.3330 + 0.0010 : ℝ) := h2
  constructor <;> nlinarith

/-- Secondary rainbow (k = 2): cos²θᵢ = (n² − 1)/8 ∈ [0.0967, 0.0975]. -/
theorem secondary_descartes (n : ℝ) (h : nWater.mem n) :
    (0.0967 : ℝ) ≤ (n ^ 2 - 1) / 8 ∧ (n ^ 2 - 1) / 8 ≤ 0.0975 := by
  obtain ⟨h1, h2⟩ := h
  have h1' : (1.3330 - 0.0010 : ℝ) ≤ n := h1
  have h2' : n ≤ (1.3330 + 0.0010 : ℝ) := h2
  constructor <;> nlinarith

/-- The secondary bow needs a more grazing ray than the primary (smaller cos²θᵢ). -/
theorem secondary_more_grazing (n : ℝ) (h : nWater.mem n) : (n ^ 2 - 1) / 8 < (n ^ 2 - 1) / 3 := by
  have := (secondary_descartes n h).2; have := (primary_descartes n h).1; linarith

end WikiPhysics.AtmosphericOptics
