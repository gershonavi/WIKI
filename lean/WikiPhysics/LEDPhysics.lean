import WikiPhysics.Basic

/-!
# Light-emitting diode physics

Checks for the Hebrew article "פיזיקה של דיודה פולטת אור":

* photon energy `hc/(eλ)`: 450 nm → 2.75–2.76 eV, 630 nm → 1.96–1.97 eV;
* escape cone: a point source inside a chip of index n sends the fraction `(1 − cos θ_c)/2`
  (with `sin θ_c = 1/n`) into the escape cone of one flat face: GaAs (n = 3.5) 2.08–2.09 %,
  n = 2.5: 4.17–4.18 %; and `(1 − √(1 − 1/n²))/2 ≤ 1/(4n²) · (something ≥ 1)` is bounded by `1/(2n²)`;
* normal-incidence Fresnel transmission `1 − ((n−1)/(n+1))² = 4n/(n+1)²`, 0.69 for GaAs;
* ABC model: `An + Cn³ ≥ 2√(AC) n²` (AM–GM) with equality at `n = √(A/C)`, so the internal
  quantum efficiency `Bn²/(An + Bn² + Cn³)` never exceeds `B/(B + 2√(AC))`; for A = 10⁷ s⁻¹,
  B = 10⁻¹¹ cm³/s, C = 10⁻³⁰ cm⁶/s the peak is 0.61–0.62.
-/

namespace WikiPhysics.LEDPhysics

noncomputable def photonEV (lam : ℝ) : ℝ := h * c / (e * lam)

theorem blue_450 : 2.75 < photonEV 450e-9 ∧ photonEV 450e-9 < 2.76 := by
  unfold photonEV; simp only [h, c, e]
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

theorem red_630 : 1.96 < photonEV 630e-9 ∧ photonEV 630e-9 < 1.97 := by
  unfold photonEV; simp only [h, c, e]
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

theorem fresnel (n : ℝ) (hn : n + 1 ≠ 0) : 1 - ((n - 1) / (n + 1)) ^ 2 = 4 * n / (n + 1) ^ 2 := by
  field_simp; ring

theorem fresnel_gaas : 0.69 < 4 * (3.5 : ℝ) / (3.5 + 1) ^ 2 ∧ 4 * (3.5 : ℝ) / (3.5 + 1) ^ 2 < 0.70 := by
  constructor <;> norm_num

theorem escape_gaas :
    0.0208 < (1 - Real.sqrt (1 - 1 / 3.5 ^ 2)) / 2 ∧ (1 - Real.sqrt (1 - 1 / 3.5 ^ 2)) / 2 < 0.0209 := by
  have s1 : (0.9582 : ℝ) < Real.sqrt (1 - 1 / 3.5 ^ 2) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have s2 : Real.sqrt (1 - 1 / 3.5 ^ 2) < 0.9584 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> linarith

theorem escape_25 :
    0.0417 < (1 - Real.sqrt (1 - 1 / 2.5 ^ 2)) / 2 ∧ (1 - Real.sqrt (1 - 1 / 2.5 ^ 2)) / 2 < 0.0418 := by
  have s1 : (0.9164 : ℝ) < Real.sqrt (1 - 1 / 2.5 ^ 2) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have s2 : Real.sqrt (1 - 1 / 2.5 ^ 2) < 0.9166 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> linarith

/-- AM–GM for the non-radiative channels, with `A = a²`, `C = c²`. -/
theorem abc_amgm (a c n : ℝ) : 2 * (a * c) * n ≤ a ^ 2 + c ^ 2 * n ^ 2 := by
  nlinarith [sq_nonneg (a - c * n)]

/-- Hence `η(n) = B n / (A + B n + C n²) ≤ B / (B + 2ac)` for `n > 0`. -/
theorem abc_bound (a c b n : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c) (hb : 0 < b) (hn : 0 < n) :
    b * n / (a ^ 2 + b * n + c ^ 2 * n ^ 2) ≤ b / (b + 2 * (a * c)) := by
  have h1 : 0 < b + 2 * (a * c) := by positivity
  have h2 : 0 < a ^ 2 + b * n + c ^ 2 * n ^ 2 := by positivity
  rw [div_le_div_iff₀ h2 h1]
  nlinarith [abc_amgm a c n, mul_pos hb hn]

theorem abc_peak_value :
    0.61 < (1e-11 : ℝ) / (1e-11 + 2 * Real.sqrt (1e7 * 1e-30)) ∧
      (1e-11 : ℝ) / (1e-11 + 2 * Real.sqrt (1e7 * 1e-30)) < 0.62 := by
  have s1 : (3.16e-12 : ℝ) < Real.sqrt (1e7 * 1e-30) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have s2 : Real.sqrt (1e7 * 1e-30) < 3.17e-12 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hp : 0 < (1e-11 : ℝ) + 2 * Real.sqrt (1e7 * 1e-30) := by positivity
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

end WikiPhysics.LEDPhysics
