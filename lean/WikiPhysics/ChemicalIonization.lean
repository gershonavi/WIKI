import WikiPhysics.Basic

/-!
# Chemical ionization (יינון כימי)

No experimental axiom. Proton affinities (NIST WebBook: CH₄ 543.5, isobutene 802.1, NH₃ 853.6,
acetone 812.0 kJ/mol), ionization energies (Ar 15.760, Xe 12.130, NO 9.264, n-hexane 10.13 eV),
the polarizability of methane (2.593 Å³) and `e²/(4πε₀) = 2.307077 × 10⁻²⁸ J m` are used as
input numbers, not as verified measurements.

Exact checks:
* proton-transfer exothermicity `PA(acetone) − PA(CH₄) = 268.5 kJ/mol`, which is between
  2.78 and 2.79 eV per molecule (dividing by `N_A e`, exact in the SI);
  with isobutane `812.0 − 802.1 = 9.9 kJ/mol`, and with ammonia the transfer is endothermic;
* charge-exchange excess energies `RE − IE` for n-hexane: Ar⁺ 5.63 eV, Xe⁺ 2.00 eV, NO⁺ −0.866 eV;
* number density of the reagent gas at 1 torr (= 101325/760 Pa) and 423.15 K: between
  2.28 × 10²² and 2.29 × 10²² m⁻³;
* Langevin capture rate `k = 2π √(α e²/(4πε₀ μ))` for CH₅⁺ + CH₄ (μ = 1.3686867 × 10⁻²⁶ kg):
  between 1.313 × 10⁻¹⁵ and 1.314 × 10⁻¹⁵ m³/s;
* nominal adduct masses: `[M+C₂H₅]⁺ = M + 29`, `[M+C₃H₅]⁺ = M + 41`, `[M+NH₄]⁺ = M + 18`.
-/

namespace WikiPhysics.ChemicalIonization

open WikiPhysics Real

def PA_CH4 : ℝ := 543.5
def PA_isobutene : ℝ := 802.1
def PA_NH3 : ℝ := 853.6
def PA_acetone : ℝ := 812.0

/-- kJ/mol to eV per molecule: divide by `N_A e / 1000`. -/
noncomputable def kJmol_to_eV (x : ℝ) : ℝ := x * 1000 / (NA * e)

theorem methane_acetone_exothermicity :
    PA_acetone - PA_CH4 = 268.5 ∧
      2.78 < kJmol_to_eV (PA_acetone - PA_CH4) ∧ kJmol_to_eV (PA_acetone - PA_CH4) < 2.79 := by
  unfold PA_acetone PA_CH4 kJmol_to_eV NA e
  refine ⟨by norm_num, ?_, ?_⟩
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

theorem isobutane_soft : PA_acetone - PA_isobutene = 9.9 ∧ PA_acetone - PA_NH3 < 0 := by
  unfold PA_acetone PA_isobutene PA_NH3; constructor <;> norm_num

theorem charge_exchange_hexane :
    (15.760 : ℝ) - 10.13 = 5.63 ∧ (12.130 : ℝ) - 10.13 = 2.0 ∧ (9.264 : ℝ) - 10.13 = -0.866 := by
  norm_num

/-- One torr in pascal (exact by definition). -/
noncomputable def torr : ℝ := 101325 / 760

theorem number_density_1torr :
    2.28e22 < torr / (kB * 423.15) ∧ torr / (kB * 423.15) < 2.29e22 := by
  unfold torr kB
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

/-- Langevin rate constant in m³/s. -/
noncomputable def langevin : ℝ := 2 * π * Real.sqrt (2.593e-30 * 2.307077e-28 / 1.3686867e-26)

theorem langevin_rate : 1.313e-15 < langevin ∧ langevin < 1.314e-15 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have s1 : 2.0906e-16 < Real.sqrt (2.593e-30 * 2.307077e-28 / 1.3686867e-26) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have s2 : Real.sqrt (2.593e-30 * 2.307077e-28 / 1.3686867e-26) < 2.0907e-16 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  unfold langevin
  constructor <;> nlinarith

theorem adduct_masses (M : ℕ) :
    M + (2 * 12 + 5 * 1) = M + 29 ∧ M + (3 * 12 + 5 * 1) = M + 41 ∧ M + (14 + 4 * 1) = M + 18 := by
  omega

end WikiPhysics.ChemicalIonization
