import WikiPhysics.Basic
import WikiPhysics.SuperfluidHelium4
import WikiPhysics.MagneticFluxQuantum

/-!
# Macroscopic quantum phenomena — תופעות קוונטיות מקרוסקופיות

**Experimental axioms: none new.** Two measured quantities are taken from other modules:
`SuperfluidHelium4.kappa_exp` (circulation quantum, 9.97e-8 ± 3 %, Vinen 1961) and
`MagneticFluxQuantum.KJ_2014` (Josephson constant, CODATA 2014, the interval given there).

* `one_planck_constant_within_error_bar`: superfluid helium and superconductors give the same `h`: with
  `h = κ m₄` from the first and `h = 2e/K_J` from the second, the two agree within 3.2 % for all values in the bars.

Exact statements: `circulation_limit` and `flux_limit` (the two special cases of `m∮v + qΦ = nh`),
`squid_interference` (sum of two sines), `josephson_phase` (φ = 2eVt/ħ solves the second Josephson equation),
`vortex_density`.
Numbers: velocity at 1 Å and 1 mm, 2.0·10⁷ vortices per m² at 1 rad/s, 41 µm² for one flux quantum in 50 µT,
483.6 MHz per µV, T* = 38 mK, hf/k_B = 0.288 K at 6 GHz, and the He-3 circulation quantum.

**Not checked:** the Bose–Einstein condensation temperatures, the crossover formula for T*, and any claim about decoherence.
-/

namespace WikiPhysics.MacroscopicQuantumPhenomena

open Real

noncomputable section

theorem one_planck_constant_within_error_bar :
    |SuperfluidHelium4.kappa_exp * SuperfluidHelium4.m4 * MagneticFluxQuantum.KJ_2014 - 2 * e| < 0.032 * (2 * e) := by
  obtain ⟨a, b⟩ := SuperfluidHelium4.kappa_measured
  obtain ⟨c, d⟩ := MagneticFluxQuantum.KJ_2014_bar
  set κ := SuperfluidHelium4.kappa_exp
  set K := MagneticFluxQuantum.KJ_2014
  have a' : (9.67e-8 : ℝ) ≤ κ := by
    have : (9.97e-8 : ℝ) - 0.30e-8 ≤ κ := a
    norm_num at this ⊢; linarith
  have b' : κ ≤ (10.27e-8 : ℝ) := by
    have : κ ≤ (9.97e-8 : ℝ) + 0.30e-8 := b
    norm_num at this ⊢; linarith
  have c' : (4.8359784e14 : ℝ) ≤ K := by
    have : (483597.8525e9 : ℝ) - 0.0060e9 ≤ K := c
    norm_num at this ⊢; linarith
  have d' : K ≤ (4.8359786e14 : ℝ) := by
    have : K ≤ (483597.8525e9 : ℝ) + 0.0060e9 := d
    norm_num at this ⊢; linarith
  have hκ : (0 : ℝ) ≤ κ := by linarith
  have hK : (0 : ℝ) ≤ K := by linarith
  have lo : (9.67e-8 : ℝ) * 4.8359784e14 ≤ κ * K := mul_le_mul a' c' (by norm_num) hκ
  have up : κ * K ≤ (10.27e-8 : ℝ) * 4.8359786e14 := mul_le_mul b' d' hK (by norm_num)
  have e1 : κ * SuperfluidHelium4.m4 * K = κ * K * (4.002602 * 1.66053906892e-27) := by
    unfold SuperfluidHelium4.m4; ring
  rw [e1, abs_lt]
  unfold e
  constructor
  · norm_num at lo ⊢; linarith
  · norm_num at up ⊢; linarith

/-- Neutral particles: `m Γ + 0·Φ = n h` gives `Γ = n h/m`. -/
theorem circulation_limit (m Γ Φ n h : ℝ) (hm : m ≠ 0) (e : m * Γ + 0 * Φ = n * h) : Γ = n * (h / m) := by
  have : m * Γ = n * h := by linarith
  rw [← mul_div_assoc, eq_div_iff hm]; linarith

/-- Deep inside a superconductor `v = 0`: `q Φ = n h` gives `Φ = n h/q`. -/
theorem flux_limit (m q Φ n h : ℝ) (hq : q ≠ 0) (e : m * 0 + q * Φ = n * h) : Φ = n * (h / q) := by
  have : q * Φ = n * h := by linarith
  rw [← mul_div_assoc, eq_div_iff hq]; linarith

theorem squid_interference (I0 a b : ℝ) :
    I0 * (Real.sin (a + b) + Real.sin (a - b)) = 2 * I0 * Real.sin a * Real.cos b := by
  rw [Real.sin_add, Real.sin_sub]; ring

/-- `φ = 2eVt/ħ` satisfies `V = (ħ/2e) dφ/dt`. -/
theorem josephson_phase (e V hb t : ℝ) (he : e ≠ 0) (hh : hb ≠ 0) :
    HasDerivAt (fun s => 2 * e * V / hb * s) (2 * e * V / hb) t ∧ hb / (2 * e) * (2 * e * V / hb) = V := by
  constructor
  · simpa using (hasDerivAt_id t).const_mul (2 * e * V / hb)
  · have : hb / (2 * e) * (2 * e * V / hb) = (hb / hb) * ((2 * e) / (2 * e)) * V := by ring
    rw [this, div_self hh, div_self (mul_ne_zero two_ne_zero he)]; ring

theorem vortex_density (nv κ Ω : ℝ) (hκ : κ ≠ 0) (e : nv * κ = 2 * Ω) : nv = 2 * Ω / κ := by
  rw [eq_div_iff hκ]; exact e

/-! ## Numbers -/

theorem core_speed :
    158 < 9.97e-8 / (2 * π * 1e-10) ∧ 9.97e-8 / (2 * π * 1e-10) < 159 ∧
    1.58e-5 < 9.97e-8 / (2 * π * 1e-3) ∧ 9.97e-8 / (2 * π * 1e-3) < 1.59e-5 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have p1 : (0 : ℝ) < 2 * π * 1e-10 := by positivity
  have p2 : (0 : ℝ) < 2 * π * 1e-3 := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ p1]; linarith
  · rw [div_lt_iff₀ p1]; linarith
  · rw [lt_div_iff₀ p2]; linarith
  · rw [div_lt_iff₀ p2]; linarith

theorem vortices_per_area : 2.0e7 < (2 : ℝ) / 9.97e-8 ∧ (2 : ℝ) / 9.97e-8 < 2.01e7 := by constructor <;> norm_num

theorem earth_field_area :
    41e-12 < h / (2 * e) / 50e-6 ∧ h / (2 * e) / 50e-6 < 42e-12 := by
  unfold h e; constructor <;> norm_num

theorem josephson_frequency : 483.5e6 < 2 * e * 1e-6 / h ∧ 2 * e * 1e-6 / h < 483.7e6 := by
  unfold h e; constructor <;> norm_num

theorem crossover_temperature : 0.038 < h * 5e9 / (2 * π * kB) ∧ h * 5e9 / (2 * π * kB) < 0.0383 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have hk : (0 : ℝ) < 2 * π * kB := by unfold kB; positivity
  constructor
  · rw [lt_div_iff₀ hk]; unfold h kB; linarith
  · rw [div_lt_iff₀ hk]; unfold h kB; linarith

theorem resonator_temperature : 0.287 < h * 6e9 / kB ∧ h * 6e9 / kB < 0.289 := by
  unfold h kB; constructor <;> norm_num

theorem helium3_quantum :
    6.61e-8 < h / (2 * 3.016 * 1.66053907e-27) ∧ h / (2 * 3.016 * 1.66053907e-27) < 6.62e-8 := by
  unfold h; constructor <;> norm_num

theorem number_fluctuation : (2.1e-10 : ℝ) ^ 2 < 1 / 2.2e19 ∧ 1 / 2.2e19 < (2.2e-10 : ℝ) ^ 2 := by
  constructor <;> norm_num

end

end WikiPhysics.MacroscopicQuantumPhenomena
