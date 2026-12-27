import WikiPhysics.Basic

/-!
# Interstellar medium (התווך הבין-כוכבי)

* **Measured value (axiom).** The frequency of the hydrogen ground-state hyperfine line (the
  21 cm line), measured with hydrogen masers: `ν = 1420.405751768 MHz`, as an axiom in
  `1420.405751768 ± 0.000000002 MHz` (the published precision is of this order; the value
  is quoted from memory).
* **Theory vs experiment.**
  - `fermi_corrected_close`: Fermi's formula `(8/3) α² cR∞ g_p (mₑ/m_p)` with the electron
    anomalous moment `(1 + aₑ)` and the reduced-mass factor `(1 + mₑ/m_p)⁻³` lies within
    `0.1 MHz` (7 × 10⁻⁵ relative) of the measured value. The remaining difference comes from
    proton structure and higher QED corrections, which are not modelled. The `0.1 MHz`
    tolerance is **ours**: it is the accuracy expected of this approximation, not a
    measurement bar.
  - `fermi_bare_excluded`: the bare Fermi formula, without those two factors, misses the
    measured value by more than `0.7 MHz`.
  The constants `α⁻¹ = 137.035999177`, `cR∞ = 3.2898419602508 × 10¹⁵ Hz`,
  `mₑ/m_p = 5.44617021487 × 10⁻⁴`, `g_p = 5.5856946893`, `aₑ = 1.15965218059 × 10⁻³` are CODATA
  central values (from memory), used as given numbers.
* **Numbers.** Thermal pressures `nT` of the phases and the pressure in pascals; the 21 cm
  wavelength, its temperature equivalent `hν/k`, and the radiative lifetime `1/A`; the
  column-density coefficient `32πν²k/(3c³hA)`; the Jeans mass (via `M_J²`) and free-fall
  time (via `t²`) of a dense core; the C II 158 μm temperature; a dispersion measure.
* **Not checked.** The Einstein coefficient `A = 2.8843 × 10⁻¹⁵ s⁻¹`, `G`, `m_H` and the solar
  mass are given numbers; the phase table, the extinction values and the synthetic profile
  of the figure are not checked.
-/

namespace WikiPhysics.InterstellarMedium
open WikiPhysics

noncomputable section

/-! ## Pressure balance of the phases (n in cm⁻³, T in K) -/

theorem nT_phases : (30 : ℝ) * 80 = 2400 ∧ (0.3 : ℝ) * 8000 = 2400 ∧ (0.003 : ℝ) * 1e6 = 3000 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

/-- P = n k T for nT = 3000 K cm⁻³ = 3 × 10⁹ K m⁻³, in Pa. -/
theorem pressure_Pa : 4.1e-14 < 3e9 * kB ∧ 3e9 * kB < 4.2e-14 := by
  unfold kB; constructor <;> norm_num

/-! ## The 21 cm line -/

def nu21 : ℝ := 1420405751.768
def A21 : ℝ := 2.8843e-15

axiom nu_meas : ℝ
/-- `1420.405751768 ± 0.000000002 MHz` (in Hz). -/
axiom nu_meas_bar : (pm 1420405751.768 0.002).mem nu_meas

theorem wavelength21 : 0.21106 < c / nu21 ∧ c / nu21 < 0.21107 := by
  unfold c nu21; constructor <;> norm_num

theorem temp21 : 0.0681 < h * nu21 / kB ∧ h * nu21 / kB < 0.0682 := by
  unfold h nu21 kB; constructor <;> norm_num

/-- Radiative lifetime 1/A in years (1 yr = 3.15576 × 10⁷ s): about 11 million years. -/
theorem lifetime21 : 1.09e7 < 1 / A21 / 3.15576e7 ∧ 1 / A21 / 3.15576e7 < 1.10e7 := by
  unfold A21; constructor <;> norm_num

/-- Column-density coefficient in cm⁻² per (K km/s): 32πν²k/(3c³hA) × 10⁻¹. -/
theorem column_coefficient :
    1.81e18 < 32 * Real.pi * nu21 ^ 2 * kB / (3 * c ^ 3 * h * A21) * 1e-1 ∧
      32 * Real.pi * nu21 ^ 2 * kB / (3 * c ^ 3 * h * A21) * 1e-1 < 1.82e18 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  unfold nu21 kB c h A21
  constructor
  · norm_num; nlinarith
  · norm_num; nlinarith

/-- Example: ∫T_B dv = 1000 K km/s gives N_H ≈ 1.8 × 10²¹ cm⁻². -/
theorem column_example : (1.8127e18 : ℝ) * 1000 = 1.8127e21 := by norm_num

/-! ## Fermi's hyperfine formula -/

def alpha : ℝ := 1 / 137.035999177
def cRinf : ℝ := 3.2898419602508e15
def r_ep : ℝ := 5.44617021487e-4
def g_p : ℝ := 5.5856946893
def a_e : ℝ := 1.15965218059e-3

def fermiBare : ℝ := 8 / 3 * alpha ^ 2 * cRinf * g_p * r_ep
def fermiCorr : ℝ := fermiBare * (1 + a_e) / (1 + r_ep) ^ 3

lemma fermiCorr_bounds : 1420.45e6 < fermiCorr ∧ fermiCorr < 1420.50e6 := by
  unfold fermiCorr fermiBare alpha cRinf g_p r_ep a_e; constructor <;> norm_num

lemma fermiBare_bounds : 1421.15e6 < fermiBare ∧ fermiBare < 1421.17e6 := by
  unfold fermiBare alpha cRinf g_p r_ep; constructor <;> norm_num

theorem fermi_corrected_close : |fermiCorr - nu_meas| < 0.1e6 := by
  obtain ⟨a, b⟩ := fermiCorr_bounds
  have hm := nu_meas_bar
  unfold pm Bar.mem at hm
  obtain ⟨m1, m2⟩ := hm
  norm_num at m1 m2
  rw [abs_lt]; constructor <;> linarith

theorem fermi_bare_excluded : 0.7e6 < fermiBare - nu_meas := by
  obtain ⟨a, _⟩ := fermiBare_bounds
  have hm := nu_meas_bar
  unfold pm Bar.mem at hm
  obtain ⟨_, m2⟩ := hm
  norm_num at m2
  linarith

/-! ## Jeans mass and free fall of a dense core: T = 10 K, n(H₂) = 10⁴ cm⁻³, μ = 2.33 -/

def G : ℝ := 6.6743e-11
def mH : ℝ := 1.6735575e-27
def Msun : ℝ := 1.989e30
def rho : ℝ := 1e10 * 2.33 * mH

/-- M_J² = (5kT/(Gμm_H))³ · 3/(4πρ); M_J between 5.3 and 5.5 solar masses. -/
theorem jeans_core :
    (5.3 * Msun) ^ 2 < (5 * kB * 10 / (G * 2.33 * mH)) ^ 3 * 3 / (4 * Real.pi * rho) ∧
      (5 * kB * 10 / (G * 2.33 * mH)) ^ 3 * 3 / (4 * Real.pi * rho) < (5.5 * Msun) ^ 2 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have hp : 0 < 4 * Real.pi * rho := by unfold rho mH; positivity
  constructor
  · rw [lt_div_iff₀ hp]; unfold Msun kB G rho; unfold mH; norm_num; nlinarith
  · rw [div_lt_iff₀ hp]; unfold Msun kB G rho; unfold mH; norm_num; nlinarith

/-- t_ff² = 3π/(32 G ρ); t_ff between 3.3 × 10⁵ and 3.4 × 10⁵ years. -/
theorem freefall_core :
    (3.3e5 * 3.15576e7) ^ 2 < 3 * Real.pi / (32 * G * rho) ∧
      3 * Real.pi / (32 * G * rho) < (3.4e5 * 3.15576e7) ^ 2 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have hp : 0 < 32 * G * rho := by unfold G rho mH; positivity
  constructor
  · rw [lt_div_iff₀ hp]; unfold G rho mH; norm_num; nlinarith
  · rw [div_lt_iff₀ hp]; unfold G rho mH; norm_num; nlinarith

/-! ## Other numbers -/

/-- C II fine-structure line at 157.74 μm: E/k between 91.1 and 91.3 K. -/
theorem cii_temperature : 91.1 < h * c / (157.74e-6 * kB) ∧ h * c / (157.74e-6 * kB) < 91.3 := by
  unfold h c kB; constructor <;> norm_num

/-- Dispersion measure of 1 kpc at n_e = 0.03 cm⁻³: 30 pc cm⁻³. -/
theorem dm_example : (0.03 : ℝ) * 1000 = 30 := by norm_num

end

end WikiPhysics.InterstellarMedium
