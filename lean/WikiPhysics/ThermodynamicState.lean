import WikiPhysics.Basic

/-!
# Thermodynamic state — one temperature, three physical systems

* Experimental axiom: k measured at the triple point of water by acoustic gas thermometry (LNE-17, Pitre
  et al.; tabulated in Fischer et al., "The Boltzmann project", Metrologia 55, R1 (2018)):
  k = 1.38064880 × 10⁻²³ J/K, u_r = 0.60 × 10⁻⁶ → [1.380647972, 1.380649628] × 10⁻²³.
  Also PTB-17 (dielectric gas) and NIM-17 (Johnson noise); all three contain the SI value.
* Theory: temperature is a state variable shared by systems in thermal equilibrium (zeroth law); each
  method's equation of state then gives the same k. The SI value 1.380649 × 10⁻²³ is inside all three.
* Excluded: identifying the triple point with 273.15 K (the 1 atm ice point) rescales k by 273.16/273.15.
* Worked numbers: molar volume, van der Waals CO₂ (critical point, pressure at 1 L/mol), Gibbs phase rule,
  exactness of dS versus inexactness of δQ.
-/

namespace WikiPhysics.ThermodynamicState

/-- LNE-17: k ∈ [1.380647972, 1.380649628] × 10⁻²³. -/
axiom k_lne : ℝ
axiom k_lne_measured : (⟨1.380647972e-23, 1.380649628e-23⟩ : Bar).mem k_lne

theorem SI_within_error_bar : (⟨1.380647972e-23, 1.380649628e-23⟩ : Bar).mem kB := by
  unfold kB; constructor <;> norm_num

theorem SI_within_ptb_and_nim :
    (⟨1.380645577e-23, 1.380650823e-23⟩ : Bar).mem kB ∧ (⟨1.380645972e-23, 1.380653428e-23⟩ : Bar).mem kB := by
  unfold kB; refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩

theorem ice_point_confusion_excluded :
    ¬ (⟨1.380647972e-23, 1.380649628e-23⟩ : Bar).mem (kB * 273.16 / 273.15) := by
  unfold kB; rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem molar_volume : 0.022413 < R * 273.15 / 101325 ∧ R * 273.15 / 101325 < 0.022414 := by
  unfold R kB NA; constructor <;> norm_num

/-- Gibbs phase rule: F = P(C+1) − (C+2)(P−1) = C − P + 2. -/
theorem phase_rule (P C : ℤ) : P * (C + 1) - (C + 2) * (P - 1) = C - P + 2 := by ring

theorem triple_point_rigid : (1 : ℤ) - 3 + 2 = 0 := by norm_num

/-- Exactness: for δQ/T = (C_V/T) dT + (nR/V) dV the cross derivatives are 0 = 0, while for
δQ = C_V dT + (nRT/V) dV they are 0 versus nR/V ≠ 0. -/
theorem heat_not_exact (n R V : ℝ) (hn : n ≠ 0) (hR : R ≠ 0) (hV : V ≠ 0) : n * R / V ≠ 0 := by
  positivity

theorem vdw_critical : 303.9 < 8 * 0.3640 / (27 * R * 4.267e-5) ∧ 8 * 0.3640 / (27 * R * 4.267e-5) < 304.1 ∧
    74.0e5 < (0.3640 : ℝ) / (27 * (4.267e-5) ^ 2) ∧ (0.3640 : ℝ) / (27 * (4.267e-5) ^ 2) < 74.1e5 := by
  unfold R kB NA; refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem vdw_pressure : 22.41e5 < R * 300 / (1e-3 - 4.267e-5) - 0.3640 / (1e-3) ^ 2 ∧
    R * 300 / (1e-3 - 4.267e-5) - 0.3640 / (1e-3) ^ 2 < 22.42e5 := by
  unfold R kB NA; constructor <;> norm_num

/-- Critical compressibility of the van der Waals gas: Z_c = p_c V_c/(R T_c) = 3/8. -/
theorem vdw_Zc (a b R : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hR : R ≠ 0) :
    (a / (27 * b ^ 2)) * (3 * b) / (R * (8 * a / (27 * R * b))) = 3 / 8 := by
  field_simp; ring

end WikiPhysics.ThermodynamicState
