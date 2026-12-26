import WikiPhysics.Basic

/-!
# Maser (מייזר)

* **Measured value (axiom).** The hydrogen-maser frequency of the ground-state hyperfine
  transition, `ν_H = 1 420 405 751.768 ± 0.002 Hz` (published value, recalled from memory).
* **Theory vs experiment.** The Fermi formula for the hyperfine splitting,
  `ν_F = (16/3) (μ_p/μ_N) (m_e/m_p) α² c R_∞`, corrected for the electron's anomalous moment
  `(1 + a_e)` and for the reduced mass `(1 + m_e/m_p)⁻³`:
  - `fermi_within_error_bar`: the corrected value differs from `ν_H` by less than `10⁻⁴ ν_H`
    (about 80 kHz out of 1420 MHz). The bar `10⁻⁴` is **ours**: it stands for the omitted QED
    and proton-structure corrections (a few `10⁻⁵`);
  - `fermi_without_anomaly_outside_error_bar`: without `(1 + a_e)` the formula misses by more
    than `10⁻³ ν_H` – the 1947 discrepancy that pointed to the anomalous magnetic moment.
  The inputs `α`, `μ_p/μ_N`, `m_p/m_e`, `R_∞`, `a_e` are CODATA 2018/2022 central values used as
  definitions: their relative uncertainties (below `2 × 10⁻¹⁰`) are negligible against the
  `10⁻⁴` bar.
* **Algebra.** `einstein_ratio`: with the Planck energy density
  `u = (8πhν³/c³)/(eˣ − 1)` and `A/B = 8πhν³/c³`, the ratio of spontaneous to stimulated rates
  is `A/(B u) = eˣ − 1`; `three_level_inversion`: in the steady state `N₂/N₁ = W τ`, so
  inversion needs `W τ > 1`.
* **Numbers.** `hν/(k_B T) ∈ (0.003818, 0.003819)` for 23.870 GHz at 300 K; wavelengths
  `c/ν_H ∈ (0.21106, 0.21107)` m and `c/23.870 GHz ∈ (0.012559, 0.012560)` m; the megamaser
  example `v² r/(G M_⊙) = 10¹² · 0.15 · 3.0857 × 10¹⁶ / 1.32712440018 × 10²⁰ ∈ (3.48, 3.49) × 10⁷`.
* **Not checked.** The Stark energies of ammonia, the exponentials in the thermal ratios,
  the maser stability figures, and the astronomical distances.
-/

namespace WikiPhysics.Maser
open WikiPhysics Real

noncomputable section

/-! ## Einstein coefficients and inversion -/

theorem einstein_ratio (K B x : ℝ) (hK : K ≠ 0) (hB : B ≠ 0) (hx : Real.exp x - 1 ≠ 0) :
    (K * B) / (B * (K / (Real.exp x - 1))) = Real.exp x - 1 := by
  first | (field_simp; ring) | field_simp

theorem three_level_inversion (W τ N1 N2 : ℝ) (hτ : 0 < τ) (hN : 0 < N1)
    (hss : W * N1 - N2 / τ = 0) : N2 / N1 = W * τ := by
  have hτ' : τ ≠ 0 := hτ.ne'
  have hN' : N1 ≠ 0 := hN.ne'
  have h2 : N2 = W * N1 * τ := by
    have e : N2 = (N2 / τ) * τ := by field_simp
    rw [e]; have : N2 / τ = W * N1 := by linarith
    rw [this]
  rw [h2]
  first | (field_simp; ring) | field_simp

/-! ## Numbers -/

theorem ammonia_x :
    (0.003818 : ℝ) < h * 23.870e9 / (kB * 300) ∧ h * 23.870e9 / (kB * 300) < 0.003819 := by
  have hh : h = 6.62607015e-34 := rfl
  have hk : kB = 1.380649e-23 := rfl
  rw [hh, hk]; constructor <;> norm_num

theorem hydrogen_wavelength :
    (0.21106 : ℝ) < c / 1420405751.768 ∧ c / 1420405751.768 < 0.21107 := by
  have hc : c = 299792458 := rfl
  rw [hc]; constructor <;> norm_num

theorem ammonia_wavelength : (0.012559 : ℝ) < c / 23.870e9 ∧ c / 23.870e9 < 0.012560 := by
  have hc : c = 299792458 := rfl
  rw [hc]; constructor <;> norm_num

theorem megamaser_mass :
    (3.48e7 : ℝ) < 1e12 * (0.15 * 3.0857e16) / 1.32712440018e20 ∧
    (1e12 : ℝ) * (0.15 * 3.0857e16) / 1.32712440018e20 < 3.49e7 := by
  constructor <;> norm_num

/-! ## Hydrogen hyperfine frequency -/

def alpha : ℝ := 7.2973525643e-3
def muP : ℝ := 2.79284734463
def mpme : ℝ := 1836.152673426
def Rinf : ℝ := 10973731.568157
def ae : ℝ := 1.15965218059e-3

/-- Fermi formula with the reduced-mass factor, Hz. -/
def nuF0 : ℝ := 16 / 3 * muP / mpme * alpha ^ 2 * c * Rinf / (1 + 1 / mpme) ^ 3
/-- Including the anomalous moment of the electron. -/
def nuF : ℝ := nuF0 * (1 + ae)

/-- Hydrogen hyperfine (21 cm) frequency, Hz. -/
axiom nuH : ℝ
axiom nuH_bar : (pm 1420405751.768 0.002).mem nuH

theorem nuF0_bounds : (1418840000 : ℝ) < nuF0 ∧ nuF0 < 1418841000 := by
  have hc : c = 299792458 := rfl
  unfold nuF0 alpha muP mpme Rinf
  rw [hc]; constructor <;> norm_num

theorem nuF_bounds : (1420485000 : ℝ) < nuF ∧ nuF < 1420486000 := by
  have hc : c = 299792458 := rfl
  unfold nuF nuF0 alpha muP mpme Rinf ae
  rw [hc]; constructor <;> norm_num

theorem fermi_within_error_bar : |nuF - nuH| < 1e-4 * nuH := by
  obtain ⟨a1, a2⟩ := nuH_bar
  simp only [pm] at a1 a2
  obtain ⟨b1, b2⟩ := nuF_bounds
  rw [abs_sub_lt_iff]; constructor <;> linarith

theorem fermi_without_anomaly_outside_error_bar : 1e-3 * nuH < |nuF0 - nuH| := by
  obtain ⟨a1, a2⟩ := nuH_bar
  simp only [pm] at a1 a2
  obtain ⟨b1, b2⟩ := nuF0_bounds
  rw [abs_sub_comm, abs_of_pos (by linarith)]
  linarith

end

end WikiPhysics.Maser
