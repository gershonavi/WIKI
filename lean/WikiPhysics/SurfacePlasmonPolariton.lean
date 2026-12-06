import WikiPhysics.Basic

/-!
# Surface plasmon polariton — worked numbers

* gold–air at 633 nm (ε₁ = −11.6, lossless): k_x²/k₀² = 11.6/10.6, κ₂²/k₀² = 1/10.6, κ₁²/k₀² = 11.6²/10.6,
  and |E_z/E_x| in air = k_x/κ₂ = √11.6;
* Drude dispersion at ck = ω_p: ω²/ω_p² = 3/2 − √5/2 = ((√5 − 1)/2)², the inverse golden ratio squared;
* silver at 780 nm (Babar & Weaver ε = −29.688 + 0.57674 i): small-loss propagation length
  L = (λ/2π)(ε′²/ε″)((|ε′|−1)/|ε′|)^{3/2} ≈ 180 μm; Baburin et al. (2018) measured 194 ± 23 μm: inside.
  Johnson & Christy optical constants (≈ 279 μm) and the amplitude-length mix-up (2L ≈ 360 μm) are excluded;
* grating coupler period 780/1.017273 ≈ 766.8 nm; spoof plasmon f = c/2a = 1.499 THz for a = 100 μm.
-/

namespace WikiPhysics.SurfacePlasmonPolariton

theorem gold_air_decay : (11.6 : ℝ) / 10.6 - 1 = 1 / 10.6 ∧ (11.6 : ℝ) / 10.6 + 11.6 = 11.6 ^ 2 / 10.6 := by
  constructor <;> norm_num

theorem field_ratio : Real.sqrt (11.6 / 10.6) / Real.sqrt (1 / 10.6) = Real.sqrt 11.6 := by
  rw [← Real.sqrt_div' _ (by norm_num : (0:ℝ) ≤ 1 / 10.6)]; congr 1; norm_num

theorem golden (s : ℝ) (hs : s ^ 2 = 5) : ((s - 1) / 2) ^ 2 = 3 / 2 - s / 2 := by
  nlinarith [hs]

/-- L(ε′, ε″) with λ = 0.78 μm, written with q = (|ε′|−1)/|ε′| and r = √q. -/
noncomputable def Lsp (p e1 e2 q r : ℝ) : ℝ := 0.78 / (2 * p) * (e1 ^ 2 / e2) * q * r

theorem L_babar_weaver (p r : ℝ) (hp1 : 3.14159 < p) (hp2 : p < 3.1416)
    (hr1 : 0.98301 < r) (hr2 : r < 0.98302) :
    (179 : ℝ) < Lsp p 29.688 0.57674 (28.688 / 29.688) r ∧ Lsp p 29.688 0.57674 (28.688 / 29.688) r < 182 := by
  unfold Lsp
  have hp : 0 < p := by linarith
  have key : 0.78 / (2 * p) * (29.688 ^ 2 / 0.57674) * (28.688 / 29.688) * r
      = (0.78 / 2 * (29.688 ^ 2 / 0.57674) * (28.688 / 29.688)) * r / p := by field_simp
  rw [key]
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

theorem sqrt_q_bounds : (0.98301 : ℝ) < Real.sqrt (28.688 / 29.688) ∧ Real.sqrt (28.688 / 29.688) < 0.98302 := by
  constructor
  · exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  · exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

axiom L_exp : ℝ
axiom L_measured : (pm 194 23).mem L_exp

theorem babar_weaver_within_error_bar (L : ℝ) (h1 : 179 < L) (h2 : L < 182) : (pm 194 23).mem L := by
  constructor <;> (change _ ≤ _; linarith)

theorem amplitude_length_excluded (L : ℝ) (h1 : 179 < L) : ¬ (pm 194 23).mem (2 * L) := by
  rintro ⟨_, hu⟩; change 2 * L ≤ (194:ℝ) + 23 at hu; linarith

theorem L_johnson_christy (p r : ℝ) (hp1 : 3.14159 < p) (hp2 : p < 3.1416)
    (hr1 : 0.98283 < r) (hr2 : r < 0.98284) :
    (217 : ℝ) < Lsp p 29.384 0.365222 (28.384 / 29.384) r := by
  unfold Lsp
  have hp : 0 < p := by linarith
  have key : 0.78 / (2 * p) * (29.384 ^ 2 / 0.365222) * (28.384 / 29.384) * r
      = (0.78 / 2 * (29.384 ^ 2 / 0.365222) * (28.384 / 29.384)) * r / p := by field_simp
  rw [key, lt_div_iff₀ hp]; nlinarith

theorem johnson_christy_excluded (L : ℝ) (h : 217 < L) : ¬ (pm 194 23).mem L := by
  rintro ⟨_, hu⟩; change L ≤ (194:ℝ) + 23 at hu; linarith

theorem grating : (766.7 : ℝ) < 780 / 1.017273 ∧ (780 : ℝ) / 1.017273 < 766.8 := by
  constructor <;> norm_num

theorem spoof : (299792458 : ℝ) / (2 * 1e-4) = 1.49896229e12 := by norm_num

end WikiPhysics.SurfacePlasmonPolariton
