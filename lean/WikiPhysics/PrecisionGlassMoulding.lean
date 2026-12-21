import WikiPhysics.Basic

/-!
# Precision glass moulding — squeeze flow, CTE mismatch, index drop, sag, scatter

* Experimental axiom: the standard atomic weight of iridium, Ar(Ir) = 192.217 ± 0.002
  (CIAAW/IUPAC); Pt–Ir is the standard anti-stick coating of moulding tools.
* Within (honest note: a consistency check with the IUPAC isotopic abundances and AME masses,
  not an independent measurement): 0.373·m(¹⁹¹Ir) + 0.627·m(¹⁹³Ir).
* Excluded: pure ¹⁹³Ir (192.963), Ar(Pt) = 195.084 and Ar(Os) = 190.23.
* Calculations: Stefan squeeze-flow force 3πμR⁴ḣ/(2h³) for μ = 10⁸ Pa·s, R = 5 mm, h = 2 mm,
  ḣ = 0.1 mm/min (≈ 61 N); differential shrinkage (α_g − α_m)ΔT·D of a 10 mm lens on a
  tungsten-carbide mould (20 µm); focal shift Δn/(n − 1)·f for Δn = 0.004, n = 1.6, f = 10 mm
  (≈ 67 µm); sag of a 10 mm aperture on a 6 mm radius (6 − √11, between 2.68 and 2.69 mm);
  total integrated scatter (4πσ/λ)² for σ = 3 nm at 550 nm (≈ 0.47 %).
-/

namespace WikiPhysics.PrecisionGlassMoulding

axiom arIr : ℝ
axiom ciaaw_iridium : (pm 192.217 0.002).mem arIr

def isotopicMean : ℝ := 0.373 * 190.9605893 + 0.627 * 192.9629216

theorem isotopic_mean_within_error_bar : (pm 192.217 0.002).mem isotopicMean := by
  unfold isotopicMean pm Bar.mem; constructor <;> norm_num

theorem pure_ir193_excluded : ¬ (pm 192.217 0.002).mem (192.9629216 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨_, h⟩; norm_num at h

theorem platinum_excluded : ¬ (pm 192.217 0.002).mem (195.084 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨_, h⟩; norm_num at h

theorem osmium_excluded : ¬ (pm 192.217 0.002).mem (190.23 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨h, _⟩; norm_num at h

/-- Squeeze force with π ∈ (3.14, 3.15): between 61 and 62 N. -/
theorem squeeze_force (p : ℝ) (hp : 3.14 < p ∧ p < 3.15) :
    (61 : ℝ) < 3 * p * 1e8 * (5e-3) ^ 4 * (0.1e-3 / 60) / (2 * (2e-3) ^ 3) ∧
      3 * p * 1e8 * (5e-3) ^ 4 * (0.1e-3 / 60) / (2 * (2e-3) ^ 3) < (62 : ℝ) := by
  obtain ⟨h1, h2⟩ := hp
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith

/-- Shrinkage mismatch for α_g − α_m = 4 × 10⁻⁶ /K over 500 K on 10 mm: 20 µm. -/
theorem cte_mismatch : (9e-6 - 5e-6 : ℝ) * 500 * 10e-3 = 20e-6 := by norm_num

/-- Focal shift from the index drop: 0.004/0.6 × 10 mm ≈ 66.7 µm. -/
theorem index_drop_focal_shift :
    (66.6 : ℝ) < 0.004 / (1.6 - 1) * 10e-3 * 1e6 ∧ (0.004 : ℝ) / (1.6 - 1) * 10e-3 * 1e6 < 66.7 := by
  constructor <;> norm_num

/-- Sag 6 − √11 of a 10 mm aperture on R = 6 mm lies between 2.68 and 2.69 mm. -/
theorem sag_bounds : (2.68 : ℝ) < 6 - Real.sqrt 11 ∧ 6 - Real.sqrt 11 < 2.69 := by
  have hs : Real.sqrt 11 ^ 2 = 11 := Real.sq_sqrt (by norm_num)
  have hn : 0 ≤ Real.sqrt 11 := Real.sqrt_nonneg 11
  constructor <;> nlinarith

/-- Total integrated scatter (4πσ/λ)² with σ = 3 nm, λ = 550 nm and π < 3.15: below 0.0048. -/
theorem scatter_small (p : ℝ) (hp : 3.14 < p ∧ p < 3.15) :
    (0.0046 : ℝ) < (4 * p * 3 / 550) ^ 2 ∧ (4 * p * 3 / 550) ^ 2 < (0.0048 : ℝ) := by
  obtain ⟨h1, h2⟩ := hp
  constructor <;> nlinarith

end WikiPhysics.PrecisionGlassMoulding
