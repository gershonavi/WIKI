import WikiPhysics.Basic

/-!
# Thermal fluctuations — Johnson noise measurement of k, and the worked numbers

* Experimental axiom: Qu et al., Metrologia 54, 549 (2017), Johnson-noise thermometry at the
  triple point of water: k = 1.3806497(38) × 10⁻²³ J/K (1σ).
* Theory (Nyquist, S_V = 4kTR): the inferred k must equal the SI value — inside the bar.
* Excluded: a "half-mode" theory S_V = 2kTR (inferred k doubled) and a "double-mode" one S_V = 8kTR (halved).
* The quantum correction hf/2kT at 600 kHz is 5.3 × 10⁻⁸, far below the 2.8 ppm bar.
* Worked examples: Einstein-formula correlation ⟨ΔT ΔS⟩ = kT, gamma-distribution variance,
  cantilever x_rms ≈ 0.20 nm, Johnson noise 12.9 μV, 1 μm³ water volume fluctuation 1.4 × 10⁻⁶,
  ideal gas ΔE/E for 1000 atoms 2.6 %, gold nanoparticle ΔT_rms ≈ 0.98 K, air number fluctuation.
-/

namespace WikiPhysics.ThermalFluctuations

/-- Qu et al. 2017: k = 1.3806497(38) × 10⁻²³ J/K. -/
axiom k_jnt : ℝ
axiom k_jnt_measured : (pm 1.3806497e-23 0.0000038e-23).mem k_jnt

theorem nyquist_within_error_bar : (pm 1.3806497e-23 0.0000038e-23).mem kB := by
  unfold kB; constructor <;> norm_num

theorem half_mode_excluded : ¬ (pm 1.3806497e-23 0.0000038e-23).mem (2 * kB) := by
  unfold kB; rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem double_mode_excluded : ¬ (pm 1.3806497e-23 0.0000038e-23).mem (kB / 2) := by
  unfold kB; rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem quantum_correction_negligible :
    h * 6e5 / (2 * kB * 273.16) < 1e-7 ∧ (1e-7 : ℝ) < 0.0000038 / 1.3806497 := by
  unfold h kB; constructor <;> norm_num

/-- Einstein fluctuation formula: with ΔS = (C_V/T)ΔT + (∂P/∂T)_V ΔV and ⟨ΔT ΔV⟩ = 0,
⟨ΔT ΔS⟩ = (C_V/T)⟨ΔT²⟩ = (C_V/T)(k T²/C_V) = k T. -/
theorem temp_entropy_correlation (k T Cv : ℝ) (hT : T ≠ 0) (hC : Cv ≠ 0) :
    Cv / T * (k * T ^ 2 / Cv) = k * T := by
  field_simp; ring

/-- Gamma density: mean m/β, variance m/β², so (ΔE)²/⟨E⟩² = 1/m. -/
theorem gamma_relative_variance (m β : ℝ) (hm : m ≠ 0) (hb : β ≠ 0) :
    (m / β ^ 2) / (m / β) ^ 2 = 1 / m := by
  field_simp

theorem cantilever_rms : 2.03e-10 < Real.sqrt (kB * 300 / 0.1) ∧ Real.sqrt (kB * 300 / 0.1) < 2.04e-10 := by
  unfold kB; constructor
  · exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  · exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

theorem johnson_rms : 1.287e-5 < Real.sqrt (4 * kB * 300 * 1e6 * 1e4) ∧
    Real.sqrt (4 * kB * 300 * 1e6 * 1e4) < 1.288e-5 := by
  unfold kB; constructor
  · exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  · exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

theorem water_volume : 1.36e-6 < Real.sqrt (kB * 300 * 4.5e-10 / 1e-18) ∧
    Real.sqrt (kB * 300 * 4.5e-10 / 1e-18) < 1.37e-6 := by
  unfold kB; constructor
  · exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  · exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

theorem gas_energy_1000 : 0.0258 < Real.sqrt (2 / (3 * 1000)) ∧ Real.sqrt (2 / (3 * 1000)) < 0.0259 := by
  constructor
  · exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  · exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

/-- Gold sphere, d = 10 nm: C = ρ (π d³/6) c with ρ = 19300, c = 129; ΔT_rms = T √(k/C). -/
theorem gold_particle (pi_val : ℝ) (hlo : 3.1415 < pi_val) (hhi : pi_val < 3.1416) :
    0.97 < 300 * Real.sqrt (kB / (19300 * (pi_val * 1e-24 / 6) * 129)) ∧
    300 * Real.sqrt (kB / (19300 * (pi_val * 1e-24 / 6) * 129)) < 0.98 := by
  unfold kB
  have hpos : 0 < 19300 * (pi_val * 1e-24 / 6) * 129 := by nlinarith
  constructor
  · have : (0.97 / 300 : ℝ) < Real.sqrt (1.380649e-23 / (19300 * (pi_val * 1e-24 / 6) * 129)) := by
      apply (Real.lt_sqrt (by norm_num)).mpr
      rw [lt_div_iff₀ hpos]; nlinarith
    linarith
  · have : Real.sqrt (1.380649e-23 / (19300 * (pi_val * 1e-24 / 6) * 129)) < (0.98 / 300 : ℝ) := by
      apply (Real.sqrt_lt' (by norm_num)).mpr
      rw [div_lt_iff₀ hpos]; nlinarith
    linarith

theorem air_number : 2.68e7 < 101325e-18 / (kB * 273.15) ∧ 101325e-18 / (kB * 273.15) < 2.69e7 := by
  unfold kB; constructor <;> norm_num

end WikiPhysics.ThermalFluctuations
