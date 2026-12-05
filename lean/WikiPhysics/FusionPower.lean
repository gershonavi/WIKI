import WikiPhysics.Basic

/-!
# Fusion power

Checks for the Hebrew article "אנרגיית היתוך":

* the D–T reaction energy `Q = (m_D + m_T - m_He4 - m_n) c²` lies between 17.58 and 17.60 MeV,
  from the measured atomic masses (AME2020 / CODATA 2022, axioms with error bars);
* momentum conservation with `E = p²/2m` gives `E_α / E_n = m_n / m_α`, so the neutron carries
  `Q m_α/(m_α + m_n)`, between 14.0 and 14.1 MeV;
* energy density of D–T fuel ≈ 3.4 × 10¹⁴ J/kg, about 7 million times that of gasoline;
* the Coulomb barrier at 3 fm, 1.44/3 MeV ≈ 0.5 MeV, is about 50 times 10 keV;
* the ignition (Lawson) condition `P_α ≥ W/τ_E` is equivalent to `n T τ_E ≥ 12 k T² / (⟨σv⟩ E_α)`;
* the engineering gain `Q_E = η_e η_h (Q + 1)`, its break-even point, and the article's example;
* the magnetic-mirror loss cone: a particle is reflected iff `sin²θ ≥ B_min / B_max`;
* the power-density scaling `P ∝ β² B⁴`: doubling `B` gives 16 times the power;
* spin polarization raises the D–T cross-section by 3/2;
* temperature conversions (1 keV ≈ 11.6 MK, 75 MK ≈ 6.5 keV), the plasma fuel mass,
  the helium production of a 1 GWe plant, and the NIF and TFTR gain ratios.
-/

namespace WikiPhysics.FusionPower

open WikiPhysics

/-! ## Measured masses (atomic masses in u) and the mass–energy conversion -/

/-- Atomic mass of deuterium, u. -/
axiom mD : ℝ
/-- AME2020: 2.01410177812(12) u. -/
axiom mD_bar : 2.01410177800 ≤ mD ∧ mD ≤ 2.01410177824
/-- Atomic mass of tritium, u. -/
axiom mT : ℝ
/-- AME2020: 3.01604928132(8) u. -/
axiom mT_bar : 3.01604928124 ≤ mT ∧ mT ≤ 3.01604928140
/-- Atomic mass of helium-4, u. -/
axiom mHe : ℝ
/-- AME2020: 4.00260325413(16) u. -/
axiom mHe_bar : 4.00260325397 ≤ mHe ∧ mHe ≤ 4.00260325429
/-- Neutron mass, u. -/
axiom mn : ℝ
/-- CODATA 2022: 1.00866491606(40) u. -/
axiom mn_bar : 1.00866491566 ≤ mn ∧ mn ≤ 1.00866491646
/-- Energy equivalent of 1 u, MeV. -/
axiom uMeV : ℝ
/-- CODATA 2022: 931.49410372(29) MeV. -/
axiom uMeV_bar : 931.49410343 ≤ uMeV ∧ uMeV ≤ 931.49410401

/-- Reaction energy of D + T → ⁴He + n, MeV (atomic masses: the electrons cancel). -/
noncomputable def Q_DT : ℝ := (mD + mT - mHe - mn) * uMeV

lemma dm_lo : (0.0188828 : ℝ) ≤ mD + mT - mHe - mn := by
  linarith [mD_bar.1, mT_bar.1, mHe_bar.2, mn_bar.2]

lemma dm_hi : mD + mT - mHe - mn ≤ 0.018883 := by
  linarith [mD_bar.2, mT_bar.2, mHe_bar.1, mn_bar.1]

/-- `Q = 17.59` MeV, as in the article. -/
theorem Q_DT_bounds : 17.58 < Q_DT ∧ Q_DT < 17.60 := by
  unfold Q_DT
  have hu1 : (931.4941 : ℝ) ≤ uMeV := by linarith [uMeV_bar.1]
  have hu2 : uMeV ≤ 931.4942 := by linarith [uMeV_bar.2]
  constructor
  · have := mul_le_mul dm_lo hu1 (by norm_num) (by linarith [dm_lo])
    norm_num at this
    linarith
  · have := mul_le_mul dm_hi hu2 (by linarith) (by norm_num)
    norm_num at this
    linarith

/-! ## How the energy is shared -/

/-- Equal and opposite momenta, `E = p²/2m`: the kinetic energies are in the inverse mass ratio. -/
theorem energy_ratio (p ma mn' : ℝ) (hp : p ≠ 0) (ha : 0 < ma) (hn : 0 < mn') :
    (p ^ 2 / (2 * ma)) / (p ^ 2 / (2 * mn')) = mn' / ma := by
  have : p ^ 2 ≠ 0 := pow_ne_zero 2 hp
  have := ha.ne'
  have := hn.ne'
  field_simp <;> ring

/-- If `E_α + E_n = Q` and `E_α m_α = E_n m_n`, the neutron gets `Q m_α / (m_α + m_n)`. -/
theorem neutron_share (Ea En Q ma mn' : ℝ) (h1 : Ea + En = Q) (h2 : Ea * ma = En * mn')
    (hpos : 0 < ma + mn') : En = Q * ma / (ma + mn') := by
  rw [eq_div_iff hpos.ne']
  linear_combination ma * h1 - h2

/-- With the article's rounded masses, the neutron carries 14.0–14.1 MeV (≈ 4/5 of 17.59). -/
theorem neutron_energy : (14.0 : ℝ) < 17.59 * 4.0026 / (4.0026 + 1.00866) ∧
    (17.59 : ℝ) * 4.0026 / (4.0026 + 1.00866) < 14.1 ∧ (17.59 : ℝ) * 4 / 5 < 14.1 ∧
    (3.4 : ℝ) < 17.59 / 5 ∧ (17.59 : ℝ) / 5 < 3.6 := by
  norm_num

/-- Energy density: 17.59 MeV per 5.03 u is ≈ 3.4 × 10¹⁴ J/kg, ≈ 7 × 10⁶ times gasoline. -/
theorem energy_density :
    3.3e14 < 17.59e6 * e / (5.03 * 1.66053906892e-27) ∧
    17.59e6 * e / (5.03 * 1.66053906892e-27) < 3.4e14 ∧
    6.9e6 < 17.59e6 * e / (5.03 * 1.66053906892e-27) / 4.6e7 ∧
    17.59e6 * e / (5.03 * 1.66053906892e-27) / 4.6e7 < 7.5e6 := by
  unfold e; norm_num

/-- Coulomb barrier at 3 fm ≈ 0.5 MeV, about 50 times a thermal energy of 10 keV. -/
theorem coulomb_barrier : (1.44 : ℝ) / 3 = 0.48 ∧ (0.48 : ℝ) / 0.010 = 48 := by norm_num

/-! ## Ignition -/

/-- `P_α = n²⟨σv⟩E_α/4 ≥ 3nkT/τ_E` ⇔ `n T τ_E ≥ 12 k T²/(⟨σv⟩ E_α)`. -/
theorem ignition (n T τ sv Ea k : ℝ) (hn : 0 < n) (hT : 0 < T) (hτ : 0 < τ) (hsv : 0 < sv)
    (hE : 0 < Ea) :
    3 * n * k * T / τ ≤ n ^ 2 / 4 * sv * Ea ↔ 12 * k * T ^ 2 / (sv * Ea) ≤ n * T * τ := by
  rw [div_le_iff₀ hτ, div_le_iff₀ (mul_pos hsv hE)]
  have key : n ^ 2 / 4 * sv * Ea * τ - 3 * n * k * T
      = n / (4 * T) * (n * T * τ * (sv * Ea) - 12 * k * T ^ 2) := by
    field_simp <;> ring
  have hc : 0 < n / (4 * T) := by positivity
  constructor
  · intro H
    have h0 : 0 ≤ n / (4 * T) * (n * T * τ * (sv * Ea) - 12 * k * T ^ 2) := by
      rw [← key]; linarith
    have := (mul_nonneg_iff_of_pos_left hc).mp h0
    linarith
  · intro H
    have h0 := mul_nonneg hc.le (by linarith : 0 ≤ n * T * τ * (sv * Ea) - 12 * k * T ^ 2)
    rw [← key] at h0
    linarith

/-! ## Engineering gain -/

/-- Engineering gain of a plant. -/
def QE (ηe ηh Q : ℝ) : ℝ := ηe * ηh * (Q + 1)

/-- Break-even `Q_E = 1` happens at `Q = 1/(η_e η_h) - 1`. -/
theorem breakeven (ηe ηh : ℝ) (h : 0 < ηe * ηh) : QE ηe ηh (1 / (ηe * ηh) - 1) = 1 := by
  unfold QE
  rw [sub_add_cancel, mul_one_div_cancel h.ne']

/-- The article's example: `η_e = 0.4`, `η_h = 0.5`, `Q = 25` give `Q_E ≈ 5`. -/
theorem example_gain : QE 0.4 0.5 25 = 5.2 := by unfold QE; norm_num

/-! ## Magnetic mirror -/

/-- With `μ = m v⊥²/2B` conserved and energy conserved, the particle (pitch `v⊥0² / v²` at
`B_min`) is reflected before `B_max` iff `v⊥0² B_max / B_min ≥ v²`, i.e. `sin²θ ≥ B_min/B_max`. -/
theorem loss_cone (v2 vp2 Bmin Bmax : ℝ) (hmin : 0 < Bmin) (hmax : 0 < Bmax) (hv : 0 < v2) :
    v2 ≤ vp2 * (Bmax / Bmin) ↔ Bmin / Bmax ≤ vp2 / v2 := by
  rw [← mul_div_assoc, le_div_iff₀ hmin, div_le_div_iff₀ hmax hv]
  constructor <;> intro H <;> linarith [mul_comm v2 Bmin]

/-! ## Superconducting magnets -/

/-- `p = β B²/2μ₀` and `P ∝ p²`: `P ∝ β² B⁴`. -/
theorem pressure_sq (β B μ : ℝ) (hμ : μ ≠ 0) : (β * B ^ 2 / (2 * μ)) ^ 2 = β ^ 2 * B ^ 4 / (4 * μ ^ 2) := by
  field_simp <;> ring

/-- Doubling the field multiplies the power density by 16. -/
theorem double_field (β B : ℝ) : β ^ 2 * (2 * B) ^ 4 = 16 * (β ^ 2 * B ^ 4) := by ring

/-! ## Spin polarization -/

/-- Only the total-spin-3/2 channel fuses (weight 4 of 2·3 = 6 states unpolarized);
fully aligned spins are all in that channel: gain 1/(4/6) = 3/2. -/
theorem spin_factor : (1 : ℝ) / (4 / (2 * 3)) = 3 / 2 := by norm_num

/-! ## Temperatures, fuel inventory, helium, measured gains -/

/-- 1 keV ≈ 11.6 million kelvin, and 75 MK ≈ 6.5 keV (exact SI constants). -/
theorem kelvin_per_keV : 1.16e7 < 1e3 * e / kB ∧ 1e3 * e / kB < 1.161e7 ∧
    6.4e3 < 75e6 * kB / e ∧ 75e6 * kB / e < 6.5e3 := by
  unfold e kB; norm_num

/-- 1000 m³ at 10²⁰ ions/m³ is 10²³ ions; at 2.5 u each, about 0.4 g of fuel. -/
theorem fuel_mass : (1000 : ℝ) * 1e20 = 1e23 ∧
    (0.41e-3 : ℝ) < 1e23 * 2.5 * 1.66053906892e-27 ∧ (1e23 : ℝ) * 2.5 * 1.66053906892e-27 < 0.42e-3 := by
  norm_num

/-- A 1 GWe plant at 1/3 efficiency (3 GW thermal) runs ≈ 1.06 × 10²¹ reactions/s and makes
≈ 220 kg of helium-4 a year. -/
theorem helium_per_year :
    1.0e21 < 3e9 / (17.59e6 * e) ∧ 3e9 / (17.59e6 * e) < 1.1e21 ∧
    200 < 3e9 / (17.59e6 * e) * 3.156e7 * (4.0026 * 1.66053906892e-27) ∧
    3e9 / (17.59e6 * e) * 3.156e7 * (4.0026 * 1.66053906892e-27) < 230 := by
  unfold e; norm_num

/-- NIF, December 2022: 3.15 MJ out for 2.05 MJ on target (gain ≈ 1.5), but ≈ 0.01 of the
322 MJ drawn by the lasers. TFTR 1994: 10.1 MW for 39.9 MW of heating, Q ≈ 0.25. -/
theorem measured_gains : 1.53 < (3.15 : ℝ) / 2.05 ∧ (3.15 : ℝ) / 2.05 < 1.54 ∧
    (3.15 : ℝ) / 322 < 0.01 ∧ 0.25 < (10.1 : ℝ) / 39.9 ∧ (10.1 : ℝ) / 39.9 < 0.26 := by
  norm_num

/-- Tritium-free D–D would avoid breeding but react ≈ 100× slower: the reactivity ratio
at 15 keV (Bosch–Hale, `FUP-2`: 2.74e-22 vs 2.87e-24 m³/s) is between 90 and 100. -/
theorem dd_vs_dt : (90 : ℝ) < 2.74e-22 / 2.87e-24 ∧ (2.74e-22 : ℝ) / 2.87e-24 < 100 := by norm_num

end WikiPhysics.FusionPower
