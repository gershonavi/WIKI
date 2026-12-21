import WikiPhysics.Basic

/-!
# Borophosphosilicate glass — boron-10, thermal neutrons and soft errors

* Experimental axiom: thermal-neutron (2200 m/s) absorption cross section of ¹⁰B,
  3838 ± 10 b (Prosdocimi & Deruytter 1962, time-of-flight transmission of B₂O₃; weighted
  mean of the values derived from a natural and an enriched sample).
* Within (consistency only — derived in the same experiment): the value deduced from the
  natural-boron cross section 760.8 b and the ¹⁰B abundance 19.81 %, after subtracting the
  ¹¹B contribution (0.0055 b).
* Excluded: the natural-boron cross section itself (760.8 b), the ¹¹B cross section
  (0.0055 b), and the Maxwellian-averaged value at 300 K, σ₀·√π/2 ≈ 3401 b — a different
  quantity from σ(2200 m/s).
* Calculations: Q of ¹⁰B(n,α)⁷Li from atomic masses (2.789–2.791 MeV); the α and ⁷Li
  energies of the 94 % branch (1.47–1.48 and 0.83–0.85 MeV); charge freed in silicon by the
  α (65–66 fC at 3.6 eV per pair); the 1/v law for natural boron (1.674 b·m/μs ÷ 0.0022);
  the macroscopic cross section of a BPSG with 4 wt% B (3.8–3.82 cm⁻¹).
-/

namespace WikiPhysics.BorophosphosilicateGlass

axiom sigma10 : ℝ
axiom prosdocimi1962 : (pm 3838 10).mem sigma10

theorem natural_boron_derivation_within_error_bar :
    (pm 3838 10).mem ((760.8 - (1 - 0.1981) * 0.0055) / 0.1981) := by
  constructor <;> norm_num

theorem natural_boron_excluded : ¬ (pm 3838 10).mem (760.8 : ℝ) := by
  rintro ⟨h, _⟩; norm_num at h

theorem boron11_excluded : ¬ (pm 3838 10).mem (0.0055 : ℝ) := by
  rintro ⟨h, _⟩; norm_num at h

theorem maxwellian_average_excluded : ¬ (pm 3838 10).mem (3401 : ℝ) := by
  rintro ⟨h, _⟩; norm_num at h

/-- Atomic masses (u) and the conversion u → MeV. -/
def mB10 : ℝ := 10.012936862
def mn : ℝ := 1.00866491606
def mLi7 : ℝ := 7.016003434
def mHe4 : ℝ := 4.00260325413
def uMeV : ℝ := 931.49410242

noncomputable def Q : ℝ := (mB10 + mn - mLi7 - mHe4) * uMeV

theorem q_window : 2.789 < Q ∧ Q < 2.791 := by
  unfold Q mB10 mn mLi7 mHe4 uMeV; constructor <;> norm_num

/-- 94 % branch: ⁷Li in its 477.6 keV excited state; momentum sharing at rest. -/
noncomputable def Qstar : ℝ := Q - 0.4776

theorem alpha_energy_window :
    1.47 < Qstar * mLi7 / (mLi7 + mHe4) ∧ Qstar * mLi7 / (mLi7 + mHe4) < 1.48 := by
  unfold Qstar Q mB10 mn mLi7 mHe4 uMeV; constructor <;> norm_num

theorem lithium_energy_window :
    0.83 < Qstar * mHe4 / (mLi7 + mHe4) ∧ Qstar * mHe4 / (mLi7 + mHe4) < 0.85 := by
  unfold Qstar Q mB10 mn mLi7 mHe4 uMeV; constructor <;> norm_num

/-- Charge (fC) freed in silicon by a 1.472 MeV α at 3.6 eV per electron–hole pair. -/
theorem alpha_charge_window :
    65 < 1.472e6 / 3.6 * e * 1e15 ∧ 1.472e6 / 3.6 * e * 1e15 < 66 := by
  unfold e; constructor <;> norm_num

theorem one_over_v_natural : (760 : ℝ) < 1.674 / 0.0022 ∧ (1.674 : ℝ) / 0.0022 < 761.5 := by
  constructor <;> norm_num

/-- Macroscopic cross section (1/cm): 4 wt% B, ρ = 2.25 g/cm³, 19.8 % ¹⁰B, σ = 3838 b. -/
theorem macroscopic_cross_section :
    3.8 < 0.04 * 2.25 / 10.81 * NA * 0.198 * 3838e-24 ∧
      0.04 * 2.25 / 10.81 * NA * 0.198 * 3838e-24 < 3.82 := by
  unfold NA; constructor <;> norm_num

end WikiPhysics.BorophosphosilicateGlass
