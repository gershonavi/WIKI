import WikiPhysics.Basic

/-!
# Scanning probe microscopy — worked numbers

* tunnelling decay constant κ = √(2mφ)/ħ for φ = 4.5 eV and the current ratio per ångström;
* integral feedback on the tunnelling current: the gap error is multiplied by (1 − g) each step;
* AFM cantilever stiffness k = E w t³/(4L³) and its thermal noise √(k_BT/k);
* piezo tube scanner deflection;
* tip–sample convolution width 4√(Rr);
* silicon atomic steps: Si(111) step = a/√3, compared with the NIST accepted value.
-/

namespace WikiPhysics.ScanningProbe

/-- κ² = 2mφ/ħ² with m = 9.1093837e-31 kg, φ = 4.5 eV, ħ = 1.054571817e-34 J s:
κ ∈ (1.08, 1.09) × 10¹⁰ m⁻¹ (checked on κ²). -/
theorem kappa_sq :
    (1.08e10 : ℝ) ^ 2 < 2 * 9.1093837e-31 * (4.5 * 1.602176634e-19) / 1.054571817e-34 ^ 2 ∧
    2 * 9.1093837e-31 * (4.5 * 1.602176634e-19) / 1.054571817e-34 ^ 2 < (1.09e10 : ℝ) ^ 2 := by
  constructor <;> norm_num

/-- Integral feedback: if the gap error is δ and the controller corrects a fraction g,
the new error is (1 − g)δ. -/
theorem feedback_step (g δ : ℝ) : δ - g * δ = (1 - g) * δ := by ring

/-- The error after n feedback steps. -/
noncomputable def err (g δ : ℝ) : ℕ → ℝ
  | 0 => δ
  | n + 1 => err g δ n - g * err g δ n

/-- After n steps the error is (1 − g)ⁿ δ₀. -/
theorem feedback_n (g δ : ℝ) (n : ℕ) : err g δ n = (1 - g) ^ n * δ := by
  induction n with
  | zero => simp [err]
  | succ n ih => rw [err, ih]; ring

/-- g = 0.5 halves the error; g = 1.5 overshoots with alternating sign; g = 2.5 diverges. -/
theorem feedback_cases : (1 - (0.5 : ℝ)) = 0.5 ∧ (1 - (1.5 : ℝ)) = -0.5 ∧ |1 - (2.5 : ℝ)| > 1 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [show (1 : ℝ) - 2.5 = -1.5 by norm_num, abs_neg]; norm_num [abs_of_pos]

/-- Cantilever spring constant: E = 169 GPa, w = 30 μm, t = 2 μm, L = 200 μm:
k = E w t³/(4L³) ∈ (1.26, 1.27) N/m. -/
theorem cantilever_k : (1.26 : ℝ) < 169e9 * 30e-6 * (2e-6) ^ 3 / (4 * (200e-6) ^ 3) ∧
    (169e9 : ℝ) * 30e-6 * (2e-6) ^ 3 / (4 * (200e-6) ^ 3) < 1.27 := by
  constructor <;> norm_num

/-- Thermal noise of the cantilever at 300 K: ⟨z²⟩ = k_BT/k = 4.14e-21/1.267 ∈ (3.2, 3.3) × 10⁻²¹ m²,
so z_rms ≈ 0.057 nm. -/
theorem thermal_noise : (3.2e-21 : ℝ) < 1.380649e-23 * 300 / 1.267 ∧
    (1.380649e-23 : ℝ) * 300 / 1.267 < 3.3e-21 := by
  constructor <;> norm_num

/-- Piezo tube lateral deflection Δx = 2√2 d₃₁ V L²/(π D h) with d₃₁ = 262 pm/V, V = 100 V,
L = 25 mm, D = 6.35 mm, h = 0.5 mm; using √2 ∈ (1.414, 1.415) and π ∈ (3.14, 3.15),
Δx ∈ (4.6, 4.7) μm. -/
theorem tube_deflection (s p : ℝ) (hs1 : 1.414 < s) (hs2 : s < 1.415) (hp1 : 3.14 < p) (hp2 : p < 3.15) :
    (4.6e-6 : ℝ) < 2 * s * 262e-12 * 100 * 0.025 ^ 2 / (p * 6.35e-3 * 0.5e-3) ∧
    2 * s * 262e-12 * 100 * 0.025 ^ 2 / (p * 6.35e-3 * 0.5e-3) < (4.7e-6 : ℝ) := by
  have hp : 0 < p * 6.35e-3 * 0.5e-3 := by positivity
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

/-- Tip convolution: apparent width of a sphere of radius r imaged with a tip of radius R is
4√(Rr); for R = 10 nm, r = 5 nm, (4√50)² = 800 and 28² < 800 < 29², so the width is 28–29 nm. -/
theorem convolution_width : (28 : ℝ) ^ 2 < 16 * (10 * 5) ∧ 16 * (10 * 5) < (29 : ℝ) ^ 2 := by
  constructor <;> norm_num

/-- Silicon lattice constant (pm), CODATA 2018. -/
def aSi : ℝ := 543.1020511

/-- Si(100) single step = a/4 ∈ (135.7, 135.8) pm. -/
theorem step100 : (135.7 : ℝ) < aSi / 4 ∧ aSi / 4 < 135.8 := by unfold aSi; constructor <;> norm_num

/-- Si(111) single (bilayer) step = d₁₁₁ = a/√3. -/
noncomputable def step111 : ℝ := aSi / Real.sqrt 3

theorem step111_bounds : (313.5 : ℝ) < step111 ∧ step111 < 313.6 := by
  have h1 : (1.7320 : ℝ) < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have h2 : Real.sqrt 3 < (1.7321 : ℝ) := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hp : 0 < Real.sqrt 3 := by linarith
  unfold step111 aSi
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

/-- NIST accepted Si(111) step height (pm): 312 ± 12 (k = 2). -/
axiom h111 : ℝ
axiom h111_measured : (pm 312 12).mem h111

theorem lattice_within_error_bar : (pm 312 12).mem step111 := by
  obtain ⟨h1, h2⟩ := step111_bounds
  constructor
  · change (312 : ℝ) - 12 ≤ _; linarith
  · change _ ≤ (312 : ℝ) + 12; linarith

/-- Mistaking the (111) step for the (100) step a/4 is excluded. -/
theorem step100_excluded : ¬ (pm 312 12).mem (aSi / 4) := by
  unfold aSi; rintro ⟨h1, h2⟩; revert h1 h2; norm_num

/-- So is a full cubic cell a. -/
theorem full_cell_excluded : ¬ (pm 312 12).mem aSi := by
  unfold aSi; rintro ⟨h1, h2⟩; revert h1 h2; norm_num

end WikiPhysics.ScanningProbe
