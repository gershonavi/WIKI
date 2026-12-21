import WikiPhysics.Basic

/-!
# Bologna bottle — frozen-in thermal stress and the Griffith–Irwin criterion

* Experimental axiom: fracture toughness of soda-lime-silica glass (71.3 SiO₂, 13.4 Na₂O,
  7.43 CaO, 5.91 MgO mol%), K_IC = 0.76 ± 0.01 MPa·m^½. The NIST ceramics database
  (NBS Technical Note 1212, Freiman, Baker & Wachtman 1985) lists 0.75 (double cantilever
  beam, N₂), 0.76 (double torsion, air) and 0.77 (double torsion, mineral oil) without
  uncertainties; the bar is the spread of these three methods — honest but weak.
* Within: the Griffith–Irwin relation K = √(E G) with G = 2γ, from the same database's
  E = 73.4 GPa and fracture energy γ = 3.86 J/m², gives 0.752–0.753 MPa·m^½. This is close
  to a consistency check, since such fracture energies are usually derived from K and E.
* Excluded: √(E γ) without the factor 2 for the two crack faces (0.53), and the toughness of
  a structural steel (50 MPa·m^½).
* Calculations: hoop stress E α ΔT / (2(1−ν)) for ΔT = 50 K (21.1–21.2 MPa); the critical
  scratch depth at that stress (0.32–0.33 mm, with π bounds); the fragment size 2G/u from the
  stored elastic energy (9.7–9.8 mm).
-/

namespace WikiPhysics.BolognaBottle

axiom kIC : ℝ
axiom nbs_tn1212 : (pm 0.76 0.01).mem kIC

/-- Young modulus (Pa) and fracture energy γ (J/m²) of the same glass. -/
def E : ℝ := 73.4e9
def gam : ℝ := 3.86

theorem griffith_irwin_within_error_bar :
    (pm 0.76 0.01).mem (Real.sqrt (E * (2 * gam)) / 1e6) := by
  unfold E gam
  have hlo : (0.75e6 : ℝ) ≤ Real.sqrt (73.4e9 * (2 * 3.86)) := by
    have h := Real.sqrt_le_sqrt (show ((0.75e6 : ℝ)) ^ 2 ≤ 73.4e9 * (2 * 3.86) by norm_num)
    rwa [Real.sqrt_sq (by norm_num)] at h
  have hhi : Real.sqrt (73.4e9 * (2 * 3.86)) ≤ 0.77e6 := by
    have h := Real.sqrt_le_sqrt (show (73.4e9 * (2 * 3.86) : ℝ) ≤ (0.77e6) ^ 2 by norm_num)
    rwa [Real.sqrt_sq (by norm_num)] at h
  have e1 : ((0.76 : ℝ) - 0.01) * 1e6 = 0.75e6 := by norm_num
  have e2 : ((0.76 : ℝ) + 0.01) * 1e6 = 0.77e6 := by norm_num
  constructor
  · rw [le_div_iff₀ (by norm_num)]; linarith
  · rw [div_le_iff₀ (by norm_num)]; linarith

theorem missing_factor_two_excluded :
    ¬ (pm 0.76 0.01).mem (Real.sqrt (E * gam) / 1e6) := by
  unfold E gam
  have h := Real.sqrt_lt_sqrt (by norm_num) (show (73.4e9 * 3.86 : ℝ) < (0.54e6) ^ 2 by norm_num)
  rw [Real.sqrt_sq (by norm_num)] at h
  rintro ⟨hl, _⟩
  rw [le_div_iff₀ (by norm_num)] at hl
  norm_num at hl; linarith

theorem steel_toughness_excluded : ¬ (pm 0.76 0.01).mem (50 : ℝ) := by
  rintro ⟨_, h⟩; norm_num at h

/-- Hoop stress (Pa) in a closed shell wall with a linear frozen-in temperature difference ΔT. -/
noncomputable def sigma (dT : ℝ) : ℝ := E * 9e-6 * dT / (2 * (1 - 0.22))

theorem hoop_stress_50K : 21.1e6 < sigma 50 ∧ sigma 50 < 21.2e6 := by
  unfold sigma E; constructor <;> norm_num

/-- Critical depth (m) of an edge scratch: a = (K / (1.12 σ))² / π, with K = 0.76 MPa·m^½
and σ = 21.17 MPa. -/
theorem critical_scratch_50K :
    3.2e-4 < (0.76e6 / (1.12 * 21.17e6)) ^ 2 / Real.pi ∧
      (0.76e6 / (1.12 * 21.17e6)) ^ 2 / Real.pi < 3.3e-4 := by
  have p1 := Real.pi_gt_d2
  have p2 := Real.pi_lt_d2
  have hp : 0 < Real.pi := Real.pi_pos
  constructor
  · rw [lt_div_iff₀ hp]; norm_num; nlinarith
  · rw [div_lt_iff₀ hp]; norm_num; nlinarith

/-- Fragment size (m) when the stored elastic energy density u = (1−ν)σ²/(3E) pays for
cracks of energy G = 2γ per unit area: L = 2G/u. -/
noncomputable def fragmentSize (dT : ℝ) : ℝ :=
  2 * (2 * gam) / ((1 - 0.22) * sigma dT ^ 2 / (3 * E))

theorem fragment_size_50K : 9.7e-3 < fragmentSize 50 ∧ fragmentSize 50 < 9.8e-3 := by
  unfold fragmentSize sigma E gam; constructor <;> norm_num

end WikiPhysics.BolognaBottle
