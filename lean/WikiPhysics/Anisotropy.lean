import WikiPhysics.Basic

/-!
# Anisotropy (אנאיזוטרופיה)

* **Measured values (axioms; values quoted from memory, bars ours).** Room-temperature elastic
  stiffnesses (GPa) of tungsten, `C₁₁ = 523.3`, `C₁₂ = 204.5`, `C₄₄ = 160.7`, and of copper,
  `C₁₁ = 168.4`, `C₁₂ = 121.4`, `C₄₄ = 75.4` (standard textbook tables). Each is an axiom with a
  **±1 %** bar of **ours**.
* **Theory vs experiment.** An elastically isotropic cubic crystal has Zener ratio
  `A = 2C₄₄/(C₁₁ − C₁₂) = 1`.
  - `tungsten_isotropy_within_error_bar`: the measured constants put tungsten's `A` in
    `[0.97, 1.05]`, which contains the isotropic value 1.
  - `copper_isotropy_outside_error_bar`: the measured constants force copper's `A > 2.9`, so the
    isotropic model is excluded.
* **Exact algebra and calculus.**
  - `cubic_tensor_is_scalar`: the component equations of invariance of a symmetric second-rank
    tensor under 90° rotations about z and x force it to be a multiple of the identity
    (Neumann's principle for cubic crystals).
  - `layered_harmonic_le_arithmetic`: for two layers, the series (harmonic) average of the
    conductivities never exceeds the parallel (arithmetic) one: `K_v ≤ K_h`.
  - `fa_isotropic`, `fa_single_axis`: fractional anisotropy is 0 for equal eigenvalues and 1 when
    only one eigenvalue is non-zero.
  - `cos4_antideriv`, `cos2_antideriv` and `photoselection_integrals`: `∫₀^π cos⁴θ sin θ dθ = 2/5`
    and `∫₀^π cos²θ sin θ dθ = 2/3` via antiderivatives (the fundamental theorem step is not
    formalised); `r0_value`: `(3 · 3/5 − 1)/2 = 2/5`.
* **Numbers.** Copper `E₁₀₀ ∈ (66.68, 66.70)` and `E₁₁₁ ∈ (191.1, 191.2)` GPa (nominal constants);
  calcite `n(45°) ∈ (1.5653, 1.5654)`; the quartz quarter-wave thickness ∈ (17.38, 17.40) μm; the
  aquifer ratio `K_h/K_v ∈ (2500, 2501)`; white-matter FA ∈ (0.798, 0.800); the Perrin example
  `2/7`; the CMB dipole `T₀ v/c ∈ (3.360, 3.365)` mK; the KOH pit depth `100/(2√2) ∈ (35.35, 35.36)` μm.
* **Not checked.** The directional Young's-modulus formula itself, the index-ellipsoid formula,
  the walk-off angle, and the eigenvalues used for brain tissue (typical illustrative values).
-/

namespace WikiPhysics.Anisotropy
open WikiPhysics

noncomputable section

/-- Zener anisotropy ratio of a cubic crystal. -/
def zener (C11 C12 C44 : ℝ) : ℝ := 2 * C44 / (C11 - C12)

axiom W11 : ℝ
axiom W12 : ℝ
axiom W44 : ℝ
/-- Tungsten stiffnesses, GPa, ±1 % (our bars). -/
axiom W11_bar : (⟨523.3 * 0.99, 523.3 * 1.01⟩ : Bar).mem W11
axiom W12_bar : (⟨204.5 * 0.99, 204.5 * 1.01⟩ : Bar).mem W12
axiom W44_bar : (⟨160.7 * 0.99, 160.7 * 1.01⟩ : Bar).mem W44

axiom Cu11 : ℝ
axiom Cu12 : ℝ
axiom Cu44 : ℝ
/-- Copper stiffnesses, GPa, ±1 % (our bars). -/
axiom Cu11_bar : (⟨168.4 * 0.99, 168.4 * 1.01⟩ : Bar).mem Cu11
axiom Cu12_bar : (⟨121.4 * 0.99, 121.4 * 1.01⟩ : Bar).mem Cu12
axiom Cu44_bar : (⟨75.4 * 0.99, 75.4 * 1.01⟩ : Bar).mem Cu44

theorem tungsten_isotropy_within_error_bar :
    0.97 ≤ zener W11 W12 W44 ∧ zener W11 W12 W44 ≤ 1.05 ∧
      (⟨0.97, 1.05⟩ : Bar).mem 1 := by
  obtain ⟨a1, a2⟩ := W11_bar
  obtain ⟨b1, b2⟩ := W12_bar
  obtain ⟨c1, c2⟩ := W44_bar
  have a1' : 523.3 * 0.99 ≤ W11 := a1
  have a2' : W11 ≤ 523.3 * 1.01 := a2
  have b1' : 204.5 * 0.99 ≤ W12 := b1
  have b2' : W12 ≤ 204.5 * 1.01 := b2
  have c1' : 160.7 * 0.99 ≤ W44 := c1
  have c2' : W44 ≤ 160.7 * 1.01 := c2
  have hpos : 0 < W11 - W12 := by linarith
  unfold zener
  refine ⟨?_, ?_, ?_⟩
  · rw [le_div_iff₀ hpos]; nlinarith
  · rw [div_le_iff₀ hpos]; nlinarith
  · show (0.97 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1.05
    constructor <;> norm_num

theorem copper_isotropy_outside_error_bar :
    2.9 < zener Cu11 Cu12 Cu44 ∧ ¬ (⟨0.97, 1.05⟩ : Bar).mem (zener Cu11 Cu12 Cu44) := by
  obtain ⟨a1, a2⟩ := Cu11_bar
  obtain ⟨b1, b2⟩ := Cu12_bar
  obtain ⟨c1, c2⟩ := Cu44_bar
  have a2' : Cu11 ≤ 168.4 * 1.01 := a2
  have b1' : 121.4 * 0.99 ≤ Cu12 := b1
  have b2' : Cu12 ≤ 121.4 * 1.01 := b2
  have a1' : 168.4 * 0.99 ≤ Cu11 := a1
  have c1' : 75.4 * 0.99 ≤ Cu44 := c1
  have hpos : 0 < Cu11 - Cu12 := by linarith
  have h : 2.9 < zener Cu11 Cu12 Cu44 := by
    unfold zener
    rw [lt_div_iff₀ hpos]; nlinarith
  refine ⟨h, ?_⟩
  rintro ⟨_, h2⟩
  have h2' : zener Cu11 Cu12 Cu44 ≤ 1.05 := h2
  linarith

/-! ## Exact algebra -/

/-- Invariance under a 90° rotation about z gives `σxx = σyy`, `σxy = −σxy`, `σxz = −σyz`,
`σyz = σxz`; about x it gives `σyy = σzz`. Together: a scalar tensor. -/
theorem cubic_tensor_is_scalar (sxx syy szz sxy sxz syz : ℝ)
    (h1 : sxx = syy) (h2 : sxy = -sxy) (h3 : sxz = -syz) (h4 : syz = sxz) (h5 : syy = szz) :
    sxy = 0 ∧ sxz = 0 ∧ syz = 0 ∧ sxx = szz ∧ syy = szz := by
  refine ⟨by linarith, by linarith, by linarith, by linarith, h5⟩

theorem layered_harmonic_le_arithmetic (d1 d2 K1 K2 : ℝ) (hd1 : 0 < d1) (hd2 : 0 < d2)
    (hK1 : 0 < K1) (hK2 : 0 < K2) :
    (d1 + d2) / (d1 / K1 + d2 / K2) ≤ (K1 * d1 + K2 * d2) / (d1 + d2) := by
  have hK1' := hK1.ne'
  have hK2' := hK2.ne'
  have hu : 0 < d1 / K1 := div_pos hd1 hK1
  have hw : 0 < d2 / K2 := div_pos hd2 hK2
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  set u := d1 / K1 with hu_def
  set w := d2 / K2 with hw_def
  have e1 : d1 = K1 * u := by rw [hu_def]; field_simp
  have e2 : d2 = K2 * w := by rw [hw_def]; field_simp
  rw [e1, e2]
  nlinarith [mul_nonneg (mul_nonneg hu.le hw.le) (sq_nonneg (K1 - K2))]

/-- Fractional anisotropy, squared: `FA² = ½ Σ(λᵢ − λⱼ)² / Σλᵢ²`. -/
def faSq (l1 l2 l3 : ℝ) : ℝ :=
  (1 / 2) * ((l1 - l2) ^ 2 + (l2 - l3) ^ 2 + (l3 - l1) ^ 2) / (l1 ^ 2 + l2 ^ 2 + l3 ^ 2)

theorem fa_isotropic (l : ℝ) : faSq l l l = 0 := by unfold faSq; simp

theorem fa_single_axis (l : ℝ) (hl : l ≠ 0) : faSq l 0 0 = 1 := by
  unfold faSq
  field_simp
  ring

theorem cos4_antideriv (t : ℝ) :
    HasDerivAt (fun x => -(Real.cos x) ^ 5 / 5) ((Real.cos t) ^ 4 * Real.sin t) t := by
  have h := (((Real.hasDerivAt_cos t).pow 5).neg).div_const 5
  refine h.congr_deriv ?_
  first | (norm_num; ring) | norm_num | (simp; ring) | ring

theorem cos2_antideriv (t : ℝ) :
    HasDerivAt (fun x => -(Real.cos x) ^ 3 / 3) ((Real.cos t) ^ 2 * Real.sin t) t := by
  have h := (((Real.hasDerivAt_cos t).pow 3).neg).div_const 3
  refine h.congr_deriv ?_
  first | (norm_num; ring) | norm_num | (simp; ring) | ring

theorem photoselection_integrals :
    (-(Real.cos Real.pi) ^ 5 / 5) - (-(Real.cos 0) ^ 5 / 5) = 2 / 5 ∧
      (-(Real.cos Real.pi) ^ 3 / 3) - (-(Real.cos 0) ^ 3 / 3) = 2 / 3 := by
  simp only [Real.cos_pi, Real.cos_zero]
  constructor <;> norm_num

theorem mean_cos_sq : (2 / 5 : ℝ) / (2 / 3) = 3 / 5 := by norm_num

theorem r0_value : (3 * (3 / 5 : ℝ) - 1) / 2 = 2 / 5 := by norm_num

theorem perrin_example : (0.4 : ℝ) / (1 + 4 / 10) = 2 / 7 := by norm_num

/-! ## Numbers -/

theorem copper_E100 : 66.68 < (168.4 - 121.4) * (168.4 + 2 * 121.4) / (168.4 + 121.4 : ℝ) ∧
    (168.4 - 121.4) * (168.4 + 2 * 121.4) / (168.4 + 121.4 : ℝ) < 66.70 := by
  constructor <;> norm_num

theorem copper_E111 : 191.1 < 3 / (1 / (168.4 + 2 * 121.4) + 1 / (75.4 : ℝ)) ∧
    3 / (1 / (168.4 + 2 * 121.4) + 1 / (75.4 : ℝ)) < 191.2 := by
  constructor <;> norm_num

theorem calcite_n45 :
    1.5653 < Real.sqrt (2 / (1 / 1.6584 ^ 2 + 1 / (1.4864 : ℝ) ^ 2)) ∧
      Real.sqrt (2 / (1 / 1.6584 ^ 2 + 1 / (1.4864 : ℝ) ^ 2)) < 1.5654 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem quartz_qwp : 17.38e-6 < (633e-9 : ℝ) / (4 * (1.5534 - 1.5443)) ∧
    (633e-9 : ℝ) / (4 * (1.5534 - 1.5443)) < 17.40e-6 := by
  constructor <;> norm_num

theorem aquifer_ratio :
    2500 < ((1e-4 + 1e-8) / 2) / (2 / (1 / 1e-4 + 1 / (1e-8 : ℝ))) ∧
      ((1e-4 + 1e-8) / 2) / (2 / (1 / 1e-4 + 1 / (1e-8 : ℝ))) < 2501 := by
  constructor <;> norm_num

theorem white_matter_fa :
    0.798 < Real.sqrt (faSq 1.7 0.3 0.3) ∧ Real.sqrt (faSq 1.7 0.3 0.3) < 0.800 := by
  unfold faSq
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem cmb_dipole : 3.360e-3 < (2.7255 : ℝ) * 369.82 / 299792.458 ∧
    (2.7255 : ℝ) * 369.82 / 299792.458 < 3.365e-3 := by
  constructor <;> norm_num

theorem koh_pit_depth : 35.35 < 100 / (2 * Real.sqrt 2) ∧ 100 / (2 * Real.sqrt 2) < 35.36 := by
  have hs1 : (1.41421 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs2 : Real.sqrt 2 < 1.41422 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hpos : 0 < 2 * Real.sqrt 2 := by positivity
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

theorem koh_tan_sq : (1 - 1 / 3 : ℝ) / (1 / 3) = 2 := by norm_num

end

end WikiPhysics.Anisotropy
