import Mathlib

/-!
# Optical tweezers (פינצטה אופטית)

What is checked (all numbers are the worked examples of the article):
* `ray_force`: `Q n P / c` for `Q = 0.1`, `n = 1.33`, `P = 100 mW` lies between 44 pN and 45 pN.
* `clausius_mossotti`: `K = (m²−1)/(m²+2)` for polystyrene in water (`m = 1.57/1.33`) lies
  between 0.1159 and 0.1160.
* `dipole_energy_step`: `(1/2)·(4π ε n² r³ K)·I/(c n ε) = 2π n r³ K I / c` (the algebra that turns
  the induced-dipole energy into the gradient potential).
* `depth_formula`: substituting `I₀ = 2P/(π w₀²)` into `2π n r³ K I₀ / c` gives `4 n r³ K P/(c w₀²)`.
* `trap_depth_kT`: for `r = 50 nm`, `w₀ = 0.5 μm`, `P = 100 mW`, `T = 298 K` the trap depth lies
  between 24.9 and 25.1 `k_B T`.
* `stiffness_rayleigh`: `κ = 4U₀/w₀²` lies between 1.6e-6 and 1.7e-6 N/m.
* `scattering_force`: `(256/3) π⁴ n⁵ r⁶ K² P /(λ⁴ w₀² c)` lies between 7 fN and 8 fN.
* `equipartition_rms`: `k_B T/κ` for `κ = 0.05 pN/nm` lies between (9.0 nm)² and (9.1 nm)².
* `corner_frequency`: `κ/(12 π² η r)` for `η = 0.89 mPa s`, `r = 0.5 μm` lies between 948 and 950 Hz.
* `lorentzian_area`: `k_B T/(π² γ) · π/(2 f_c)` with `f_c = κ/(2πγ)` equals `k_B T/κ`, so the
  power-spectrum method and equipartition agree.
* `hooke_example`: 0.05 pN/nm × 50 nm = 2.5 pN.
* `kinesin_step_within_error_bar`, `kinesin_work_below_atp`.

**Experimental axioms (our bars).**
* `kinesin_step_measured`: the kinesin step measured with optical traps (Svoboda, Schmidt,
  Schnapp and Block, 1993: "8 nm steps") lies between 7.5 and 8.5 nm. The bar is ours.
* `kinesin_stall_measured`: the stall force of kinesin lies between 5 and 8 pN. Reported values
  are about 5–7 pN; the bar is ours and wide.
The microtubule dimer period 8.2 nm and the ATP free energy (at least 80 pN nm, about 20 k_B T
under cellular conditions) are inputs quoted from memory, not derived.

Not checked: the Rayleigh cross-section formula itself, the ray-optics trapping efficiency `Q`,
the Langevin/Fourier derivation of the spectrum, the maximal gradient force (it needs `e^{-1/2}`)
and the figure.
-/

namespace WikiPhysics.OpticalTweezers

noncomputable section

/-- Speed of light (exact SI). -/
def c : ℝ := 299792458
/-- Boltzmann constant (exact SI). -/
def kB : ℝ := 1.380649e-23
/-- `k_B T` at 298 K. -/
def kT : ℝ := kB * 298

theorem ray_force : (44e-12 : ℝ) < 0.1 * 1.33 * 0.1 / c ∧ 0.1 * 1.33 * 0.1 / c < (45e-12 : ℝ) := by
  unfold c; constructor <;> norm_num

/-- Clausius–Mossotti factor. -/
def K : ℝ := ((1.57 / 1.33) ^ 2 - 1) / ((1.57 / 1.33) ^ 2 + 2)

theorem clausius_mossotti : (0.1159 : ℝ) < K ∧ K < (0.1160 : ℝ) := by
  unfold K; constructor <;> norm_num

theorem dipole_energy_step (ε n r K I c : ℝ) (hε : ε ≠ 0) (hn : n ≠ 0) (hc : c ≠ 0) :
    (1 / 2) * (4 * Real.pi * ε * n ^ 2 * r ^ 3 * K) * (I / (c * n * ε))
      = 2 * Real.pi * n * r ^ 3 * K * I / c := by
  first | (field_simp; ring) | field_simp

theorem depth_formula (n r K P c w : ℝ) (hc : c ≠ 0) (hw : w ≠ 0) :
    2 * Real.pi * n * r ^ 3 * K * (2 * P / (Real.pi * w ^ 2)) / c = 4 * n * r ^ 3 * K * P / (c * w ^ 2) := by
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  first | (field_simp; ring) | field_simp

/-- Trap depth `4 n r³ K P / (c w₀²)` for the worked example. -/
def U0 : ℝ := 4 * 1.33 * (50e-9) ^ 3 * K * 0.1 / (c * (0.5e-6) ^ 2)

theorem trap_depth_kT : (24.9 : ℝ) < U0 / kT ∧ U0 / kT < (25.1 : ℝ) := by
  unfold U0 kT kB K c; constructor <;> norm_num

theorem stiffness_rayleigh : (1.6e-6 : ℝ) < 4 * U0 / (0.5e-6) ^ 2 ∧ 4 * U0 / (0.5e-6) ^ 2 < (1.7e-6 : ℝ) := by
  unfold U0 K c; constructor <;> norm_num

/-- Scattering force without the factor `π⁴`. -/
def Fs0 : ℝ := (256 / 3) * 1.33 ^ 5 * (50e-9) ^ 6 * K ^ 2 * 0.1 / ((1.064e-6) ^ 4 * (0.5e-6) ^ 2 * c)

theorem scattering_force : (7e-15 : ℝ) < Fs0 * Real.pi ^ 4 ∧ Fs0 * Real.pi ^ 4 < (8e-15 : ℝ) := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have p1 : (3.1415 : ℝ) ^ 4 < Real.pi ^ 4 := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
  have p2 : Real.pi ^ 4 < (3.1416 : ℝ) ^ 4 := pow_lt_pow_left₀ h2 (by positivity) (by norm_num)
  have hF : (7.4e-17 : ℝ) < Fs0 ∧ Fs0 < (7.9e-17 : ℝ) := by
    unfold Fs0 K c; constructor <;> norm_num
  constructor
  · nlinarith [hF.1, p1]
  · nlinarith [hF.2, p2]

theorem equipartition_rms : (9.0e-9 : ℝ) ^ 2 < kT / 5e-5 ∧ kT / 5e-5 < (9.1e-9 : ℝ) ^ 2 := by
  unfold kT kB; constructor <;> norm_num

theorem corner_frequency :
    (948 : ℝ) < 5e-5 / (12 * Real.pi ^ 2 * 0.89e-3 * 0.5e-6) ∧
      5e-5 / (12 * Real.pi ^ 2 * 0.89e-3 * 0.5e-6) < (950 : ℝ) := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have p1 : (3.1415 : ℝ) ^ 2 < Real.pi ^ 2 := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
  have p2 : Real.pi ^ 2 < (3.1416 : ℝ) ^ 2 := pow_lt_pow_left₀ h2 (by positivity) (by norm_num)
  have hpos : (0 : ℝ) < 12 * Real.pi ^ 2 * 0.89e-3 * 0.5e-6 := by positivity
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

theorem lorentzian_area (kT γ κ : ℝ) (hγ : γ ≠ 0) (hκ : κ ≠ 0) :
    kT / (Real.pi ^ 2 * γ) * (Real.pi / (2 * (κ / (2 * Real.pi * γ)))) = kT / κ := by
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  first | (field_simp; ring) | field_simp

theorem hooke_example : (0.05e-12 / 1e-9 : ℝ) * 50e-9 = 2.5e-12 := by norm_num

/-- Measured kinesin step, in nm (our bar around the published "8 nm"). -/
axiom kinesin_step : ℝ
axiom kinesin_step_measured : (7.5 : ℝ) < kinesin_step ∧ kinesin_step < 8.5

/-- Measured kinesin stall force, in pN (our bar). -/
axiom kinesin_stall : ℝ
axiom kinesin_stall_measured : (5 : ℝ) < kinesin_stall ∧ kinesin_stall < 8

/-- Microtubule tubulin-dimer period in nm (input from memory). -/
def dimer_period : ℝ := 8.2

/-- One dimer per step: the predicted step lies inside the measured bar. -/
theorem kinesin_step_within_error_bar :
    7.5 < dimer_period ∧ dimer_period < 8.5 ∧ |kinesin_step - dimer_period| < 1 := by
  have h := kinesin_step_measured
  unfold dimer_period
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [abs_lt]; constructor <;> linarith [h.1, h.2]

/-- Work per step at stall is below the ATP free energy (≥ 80 pN nm): energy conservation holds. -/
theorem kinesin_work_below_atp : kinesin_stall * kinesin_step < 80 := by
  have h1 := kinesin_step_measured
  have h2 := kinesin_stall_measured
  nlinarith [h1.1, h1.2, h2.1, h2.2]

end

end WikiPhysics.OpticalTweezers
