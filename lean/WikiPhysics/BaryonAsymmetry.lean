import WikiPhysics.Basic

/-!
# אסימטריה בריונית — the baryon-to-photon ratio

* photon number density `n_γ = 16 π ζ(3) (k_B T / h c)³ ≈ 20.3 T³ cm⁻³`, ≈ 411 cm⁻³ today;
* the conversion 1 eV ↔ 11 604.5 K (so 3000 K ≈ 0.26 eV);
* degrees-of-freedom counting: `g_* = 106.75` in the full Standard Model, `g_{*s} = 43/11` today,
  and `s ≈ 7.04 n_γ`;
* the measured baryon density (an axiom with an error bar) gives `η ≈ 6.1 × 10⁻¹⁰`.
-/

namespace WikiPhysics.BaryonAsymmetry
open WikiPhysics

/-- Apéry's constant ζ(3), to the precision used here. -/
axiom zeta3 : ℝ
axiom zeta3_bar : (pm 1.2020569 0.0000001).mem zeta3

/-- `k_B/(h c)` in cm⁻¹ K⁻¹ lies between 0.69503 and 0.69504. -/
theorem kB_over_hc : 0.69503 < kB / (h * c) / 100 ∧ kB / (h * c) / 100 < 0.69504 := by
  unfold kB h c
  constructor <;> norm_num

/-- The coefficient `16 π ζ(3) (k_B/hc)³` (cm⁻³ K⁻³) lies between 20.2 and 20.4.
(Derivation: `n = (1/π²)(k_BT/ħc)³ · 2ζ(3)` and `ħ = h/2π`, so `n = 16 π ζ(3) (k_BT/hc)³`.) -/
theorem photon_coefficient :
    20.2 < 16 * Real.pi * zeta3 * (kB / (h * c) / 100) ^ 3 ∧
    16 * Real.pi * zeta3 * (kB / (h * c) / 100) ^ 3 < 20.4 := by
  obtain ⟨k1, k2⟩ := kB_over_hc
  obtain ⟨z1, z2⟩ := zeta3_bar
  simp only [pm] at z1 z2
  have p1 := Real.pi_gt_d2
  have p2 := Real.pi_lt_d2
  set q := kB / (h * c) / 100
  have q3a : (0.69503 : ℝ) ^ 3 < q ^ 3 := pow_lt_pow_left₀ k1 (by norm_num) (by norm_num)
  have q3b : q ^ 3 < (0.69504 : ℝ) ^ 3 := pow_lt_pow_left₀ k2 (by linarith) (by norm_num)
  have hpz1 : 3.14 * 1.2020568 < Real.pi * zeta3 := by nlinarith
  have hpz2 : Real.pi * zeta3 < 3.15 * 1.2020570 := by nlinarith
  have lo : 3.14 * 1.2020568 * (0.69503 : ℝ) ^ 3 < (Real.pi * zeta3) * q ^ 3 :=
    mul_lt_mul'' hpz1 q3a (by norm_num) (by norm_num)
  have hi : (Real.pi * zeta3) * q ^ 3 < 3.15 * 1.2020570 * (0.69504 : ℝ) ^ 3 :=
    mul_lt_mul'' hpz2 q3b (by linarith) (by linarith)
  constructor <;> nlinarith

/-- Today, `T = 2.725 K`: `20.287 × 2.725³ ≈ 410.5` photons per cm³. -/
theorem photons_today : 410 < 20.287 * (2.725 : ℝ) ^ 3 ∧ 20.287 * (2.725 : ℝ) ^ 3 < 411 := by
  constructor <;> norm_num

/-- 1 eV corresponds to `e/k_B ≈ 11 604.5 K`, so the decoupling temperature 3000 K is
`k_B T ≈ 0.26 eV` (not 0.3 eV via 10.08 × 10³ K/eV). -/
theorem eV_in_K : 11604 < e / kB ∧ e / kB < 11605 := by
  unfold e kB
  constructor <;> norm_num

theorem decoupling_eV : 0.258 < (3000 : ℝ) / 11604.5 ∧ (3000 : ℝ) / 11604.5 < 0.259 := by
  constructor <;> norm_num

/-- Full Standard Model: 28 bosonic states (γ 2, W±,Z 9, gluons 16, Higgs 1) and 90 fermionic
states (quarks 72, charged leptons 12, neutrinos 6), so `g_* = 28 + (7/8)·90 = 106.75`. -/
theorem gstar_SM : (2 + 9 + 16 + 1 : ℝ) + 7 / 8 * (72 + 12 + 6) = 106.75 := by norm_num

/-- After e± annihilation and neutrino decoupling, `(T_ν/T)³ = 4/11`, so the entropy count is
`g_{*s} = 2 + (7/8)·6·(4/11) = 43/11 ≈ 3.909`. -/
theorem gstar_s_today : (2 : ℝ) + 7 / 8 * 6 * (4 / 11) = 43 / 11 := by norm_num

/-- `s / n_γ = (2π²/45 · g_{*s}) / (2ζ(3)/π²) = π⁴ g_{*s} / (45 ζ(3))`, between 7.0 and 7.1. -/
theorem entropy_per_photon :
    7.0 * (45 * zeta3) < Real.pi ^ 4 * (43 / 11) ∧ Real.pi ^ 4 * (43 / 11) < 7.1 * (45 * zeta3) := by
  obtain ⟨z1, z2⟩ := zeta3_bar
  simp only [pm] at z1 z2
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have a : (3.1415 : ℝ) ^ 4 < Real.pi ^ 4 := pow_lt_pow_left₀ p1 (by norm_num) (by norm_num)
  have b : Real.pi ^ 4 < (3.1416 : ℝ) ^ 4 := pow_lt_pow_left₀ p2 (by linarith) (by norm_num)
  constructor <;> nlinarith

/-- Measured baryon density `Ω_b h² = 0.02237 ± 0.00015` (Planck 2018). -/
axiom omega_b_h2 : ℝ
axiom omega_b_h2_bar : (pm 0.02237 0.00015).mem omega_b_h2

/-- Critical density divided by `h²`, in kg/m³ (`3 H² / 8πG` with `H = 100 h` km/s/Mpc). -/
def rho_crit_h2 : ℝ := 1.87834e-26
/-- Proton mass, kg. -/
def m_p : ℝ := 1.67262192e-27

/-- Baryon number density `n_b = Ω_b h² ρ_c/h² / m_p` lies between 0.249 and 0.254 per m³
(about one proton per four cubic metres). -/
theorem baryon_density :
    0.249 < omega_b_h2 * rho_crit_h2 / m_p ∧ omega_b_h2 * rho_crit_h2 / m_p < 0.254 := by
  obtain ⟨o1, o2⟩ := omega_b_h2_bar
  simp only [pm] at o1 o2
  unfold rho_crit_h2 m_p
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith

/-- With 410.5 photons per cm³ = 4.105 × 10⁸ per m³, `η = n_b / n_γ` is between 6.0 and 6.2 × 10⁻¹⁰. -/
theorem eta_value :
    6.0e-10 < omega_b_h2 * rho_crit_h2 / m_p / 4.105e8 ∧
    omega_b_h2 * rho_crit_h2 / m_p / 4.105e8 < 6.2e-10 := by
  obtain ⟨d1, d2⟩ := baryon_density
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith

/-- The toy picture: one extra quark per billion pairs leaves 1 quark and ~2 × 10⁹ photons
(two photons per annihilated pair), a ratio of 5 × 10⁻¹⁰ — the right order of magnitude. -/
theorem toy_ratio : (1 : ℝ) / (2 * 1e9) = 5e-10 := by norm_num

end WikiPhysics.BaryonAsymmetry
