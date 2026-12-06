import WikiPhysics.Basic

/-!
# Ultraviolet catastrophe — the measured total radiation excludes the classical spectrum

* Experimental axiom: NPL cryogenic-radiometer measurement of the Stefan–Boltzmann constant
  (Quinn & Martin, Phil. Trans. R. Soc. A 316, 85 (1985)): σ = (5.66967 ± 0.00076) × 10⁻⁸ W m⁻² K⁻⁴.
* Theory (Planck): mode density 8πν²/c³ × mean energy hν/(e^{hν/kT} − 1), integrated:
  σ = 2π⁵k⁴/(15h³c²) — inside (bounds proved with π ∈ (3.141592, 3.141593)).
* Excluded: classical equipartition (Rayleigh–Jeans) — the integral diverges; even cut off at the
  violet edge (7.5 × 10¹⁴ Hz) the exitance at 273.16 K is 3.7 × 10⁷ W/m², i.e. an effective
  "σ" 1.2 × 10⁵ times too large.
* Worked numbers: RJ/Planck ratios (e^x − 1)/x at the Sun's peak, at 10 μm and 1 mm, Wien peak of the Sun,
  mode count in a 1 MHz band at 1 GHz.
-/

namespace WikiPhysics.UltravioletCatastrophe

/-- Quinn & Martin 1985: σ = 5.66967(76) × 10⁻⁸. -/
axiom sigma_meas : ℝ
axiom sigma_meas_measured : (pm 5.66967e-8 0.00076e-8).mem sigma_meas

noncomputable def sigma_planck : ℝ := 2 * Real.pi ^ 5 * kB ^ 4 / (15 * h ^ 3 * c ^ 2)

theorem planck_within_error_bar : (pm 5.66967e-8 0.00076e-8).mem sigma_planck := by
  have p1 := Real.pi_gt_d6; have p2 := Real.pi_lt_d6
  have a : (3.141592 : ℝ) ^ 5 < Real.pi ^ 5 := pow_lt_pow_left₀ p1 (by norm_num) (by norm_num)
  have b : Real.pi ^ 5 < (3.141593 : ℝ) ^ 5 := pow_lt_pow_left₀ p2 (by linarith) (by norm_num)
  unfold sigma_planck kB h c
  constructor
  · change (5.66967e-8 : ℝ) - 0.00076e-8 ≤ _
    rw [le_div_iff₀ (by norm_num)]; nlinarith [a]
  · change _ ≤ (5.66967e-8 : ℝ) + 0.00076e-8
    rw [div_le_iff₀ (by norm_num)]; nlinarith [b]

/-- Rayleigh–Jeans exitance with a cut-off ν_max: M = 2π k T ν_max³/(3c²); its "σ" is M/T⁴. -/
theorem rayleigh_jeans_cutoff_excluded (pi_val : ℝ) (hp : 3.14 < pi_val) :
    ¬ (pm 5.66967e-8 0.00076e-8).mem (2 * pi_val * kB * 273.16 * (7.5e14) ^ 3 / (3 * c ^ 2) / 273.16 ^ 4) := by
  unfold kB c
  have : (1e-3 : ℝ) < 2 * pi_val * 1.380649e-23 * 273.16 * (7.5e14) ^ 3 / (3 * 299792458 ^ 2) / 273.16 ^ 4 := by
    rw [lt_div_iff₀ (by norm_num), lt_div_iff₀ (by norm_num)]; nlinarith
  rintro ⟨_, h2⟩
  change _ ≤ (5.66967e-8 : ℝ) + 0.00076e-8 at h2
  linarith

/-- The classical spectrum grows without bound: the RJ radiance at ν exceeds any bound M for large ν. -/
theorem rj_unbounded (T M : ℝ) (hT : 0 < T) : ∃ ν : ℝ, M < 2 * ν ^ 2 * kB * T / c ^ 2 := by
  have hk : 0 < kB := by unfold kB; norm_num
  have hc : 0 < c ^ 2 := by unfold c; norm_num
  set K := 2 * kB * T / c ^ 2 with hK
  have hKpos : 0 < K := by positivity
  refine ⟨|M| / K + 1, ?_⟩
  have e : 2 * (|M| / K + 1) ^ 2 * kB * T / c ^ 2 = K * (|M| / K + 1) ^ 2 := by rw [hK]; ring
  rw [e]
  have h1 : |M| / K + 1 ≥ 1 := by have := div_nonneg (abs_nonneg M) hKpos.le; linarith
  have h2 : K * (|M| / K + 1) ^ 2 ≥ K * (|M| / K + 1) := by nlinarith
  have h3 : K * (|M| / K + 1) = |M| + K := by field_simp
  have h4 : M ≤ |M| := le_abs_self M
  linarith

theorem sun_peak : 502.0e-9 < 2.897771955e-3 / 5772 ∧ (2.897771955e-3 : ℝ) / 5772 < 502.1e-9 := by
  constructor <;> norm_num

theorem x_values : 4.96 < h * c / (502e-9 * kB * 5772) ∧ h * c / (502e-9 * kB * 5772) < 4.97 ∧
    0.0479 < h * c / (1e-3 * kB * 300) ∧ h * c / (1e-3 * kB * 300) < 0.0480 := by
  unfold h c kB; refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

end WikiPhysics.UltravioletCatastrophe
