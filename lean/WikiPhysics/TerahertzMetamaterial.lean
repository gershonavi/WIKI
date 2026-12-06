import WikiPhysics.Basic

/-!
# Terahertz metamaterials — the substrate index and the worked numbers

* Experimental axiom: refractive index of high-resistivity float-zone silicon, THz-TDS 0.5–4.5 THz
  (Dai, Zhang, Zhang, Grischkowsky, JOSA B 21, 1379 (2004)): n = 3.4175 ± 0.0002.
* Theory: non-polar crystal, no one-phonon absorption → dispersion-free n = √ε_s, with ε_s = 11.68.
* Excluded: the visible-light index (3.88) and the textbook ε_s = 11.9 (√11.9 = 3.4496).
* Worked numbers: 1 THz ↔ 300 μm ↔ 48 K; kT(300 K)/h = 6.25 THz; SRR negative-μ band 1.25–1.494 THz;
  f₀ ∝ 1/L scaling; photo-carrier conductivity 801 S/m; depletion width 1.51 μm; absorber reflection;
  substrate-sensor shift.
-/

namespace WikiPhysics.TerahertzMetamaterial

/-- Dai et al. 2004: n(Si, THz) = 3.4175 ± 0.0002. -/
axiom n_si : ℝ
axiom n_si_measured : (pm 3.4175 0.0002).mem n_si

theorem sqrt_eps_within_error_bar : (pm 3.4175 0.0002).mem (Real.sqrt 11.68) := by
  constructor
  · exact le_of_lt ((Real.lt_sqrt (by norm_num)).mpr (by norm_num))
  · exact le_of_lt ((Real.sqrt_lt' (by norm_num)).mpr (by norm_num))

theorem optical_index_excluded : ¬ (pm 3.4175 0.0002).mem 3.88 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem textbook_eps_excluded : ¬ (pm 3.4175 0.0002).mem (Real.sqrt 11.9) := by
  rintro ⟨_, h2⟩
  have : (3.4177 : ℝ) < Real.sqrt 11.9 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  change Real.sqrt 11.9 ≤ 3.4175 + 0.0002 at h2
  linarith

/-- The bar pins the static permittivity: n² ∈ [11.6779, 11.6807]. -/
theorem eps_window (x : ℝ) (hx : (pm 3.4175 0.0002).mem x) : 11.6779 < x ^ 2 ∧ x ^ 2 < 11.6807 := by
  obtain ⟨h1, h2⟩ := hx
  change (3.4175 : ℝ) - 0.0002 ≤ x at h1
  change x ≤ (3.4175 : ℝ) + 0.0002 at h2
  constructor <;> nlinarith

theorem one_THz : c / 1e12 = 2.99792458e-4 ∧ 47.99 < h * 1e12 / kB ∧ h * 1e12 / kB < 48.0 := by
  unfold c h kB; refine ⟨by norm_num, by norm_num, by norm_num⟩

theorem thermal_crossover : 6.25e12 < kB * 300 / h ∧ kB * 300 / h < 6.26e12 := by
  unfold kB h; constructor <;> norm_num

theorem srr_band : 1.494 < 1.25 / Real.sqrt 0.7 ∧ 1.25 / Real.sqrt 0.7 < 1.4941 := by
  have hpos : 0 < Real.sqrt 0.7 := Real.sqrt_pos.mpr (by norm_num)
  have h1 : Real.sqrt 0.7 < 0.83667 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have h2 : 0.83663 < Real.sqrt 0.7 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

theorem scaling_D3 : (0.8 : ℝ) ≤ 1.25 * 26 / 36 ∧ (1.25 : ℝ) * 26 / 36 ≤ 1.0 := by
  constructor <;> norm_num

theorem photo_conductivity : 1e22 * e * 0.5 = (801.088317 : ℝ) := by unfold e; norm_num

theorem depletion_width :
    1.51e-6 < Real.sqrt (2 * 12.9 * 8.8541878188e-12 * 16 / (e * 1e22)) ∧
    Real.sqrt (2 * 12.9 * 8.8541878188e-12 * 16 / (e * 1e22)) < 1.511e-6 := by
  unfold e; constructor
  · exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  · exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

theorem absorber : ((1.2 - 1 : ℝ) / (1.2 + 1)) ^ 2 < 0.0083 ∧ 1 - ((1.2 - 1 : ℝ) / (1.2 + 1)) ^ 2 > 0.99 := by
  constructor <;> norm_num

theorem sensor_shift : 0.954 < Real.sqrt (6.34 / 6.965) ∧ Real.sqrt (6.34 / 6.965) < 0.9541 := by
  constructor
  · exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  · exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

end WikiPhysics.TerahertzMetamaterial
