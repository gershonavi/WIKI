import WikiPhysics.Basic

/-!
# Free neutron (נייטרון חופשי)

* **Experimental axioms (published values, combined in quadrature by us).**
  - Bottle: UCNτ, Musedinovic et al. (2025), `τ = 877.82 ± 0.22 (stat) +0.20/−0.17 (syst) s`;
    we use the symmetric bar `±0.30 s` (stat ⊕ the larger systematic side).
  - Beam: Yue et al. (2013), `τ = 887.7 ± 1.2 (stat) ± 1.9 (syst) s`; bar `±2.3 s`
    (quadrature sum 2.25 s, rounded up).
  - Axial coupling, PERKEO III (Märkisch et al. 2019): `|λ| = 1.27641 ± 0.00056`
    (stat 0.00045 ⊕ syst 0.00033).
  - `|V_ud| = 0.97373 ± 0.00031` from superallowed 0⁺→0⁺ decays (Hardy & Towner 2020).
  - **Theory input with a theory bar (not a measurement):** the constant of Czarnecki,
    Marciano and Sirlin (2018), `τ |V_ud|² (1 + 3λ²) = 4908.6 ± 1.9 s`.
* **Theorems.** `beam_bottle_disjoint`: the two bars do not overlap (beam is longer by
  more than 7 s). `discrepancy_between_4_and_5_sigma`: with the published components the
  difference is between 4σ and 5σ. `sm_lifetime_bounds`: the Standard-Model formula with the
  bars above gives 877.6 s < τ_SM < 881.0 s; `sm_excludes_beam` and `sm_near_bottle`.
  `cms_constant_bounds` checks that `2π³ħ / (G_F² m_e⁵ f (1+RC))` with `f = 1.6887`,
  `RC = 0.03886` lies between 4900 and 4920 s (π via `Real.pi_gt_d4`/`Real.pi_lt_d4`).
* **Kinematics (CODATA 2018 masses entered as numerals; their uncertainties are far below
  the bounds).** Q value between 0.78233 and 0.78234 MeV; maximum electron kinetic energy
  and maximum proton recoil (751 eV).
* **Ultracold neutrons.** `m_n g` between 102.5 and 102.55 neV per metre; the Fermi
  potential `2πħ² N b / m_n` of ⁵⁸Ni with `N = 9.14e28 m⁻³`, `b = 14.4 fm` lies between
  342 and 344 neV; the speed at 343 neV satisfies 64 < v² < 67.3 (m/s)².
* **Not checked.** The phase-space integral f and the radiative correction are inputs.
-/

namespace WikiPhysics.FreeNeutron
open WikiPhysics

/-! ## Kinematics, MeV -/
noncomputable def mn : ℝ := 939.56542052
noncomputable def mp : ℝ := 938.27208816
noncomputable def me' : ℝ := 0.51099895

noncomputable def Q : ℝ := mn - mp - me'

theorem Q_bounds : (0.78233 : ℝ) < Q ∧ Q < 0.78234 := by
  unfold Q mn mp me'; constructor <;> norm_num

/-- Maximum electron kinetic energy (proton recoil included), MeV. -/
noncomputable def Te_max : ℝ := (mn ^ 2 + me' ^ 2 - mp ^ 2) / (2 * mn) - me'

theorem Te_max_bounds : (0.78157 : ℝ) < Te_max ∧ Te_max < 0.78159 := by
  unfold Te_max mn mp me'; constructor <;> norm_num

/-- Maximum proton recoil kinetic energy, MeV. -/
noncomputable def Tp_max : ℝ := ((mn - mp) ^ 2 - me' ^ 2) / (2 * mn)

theorem Tp_max_bounds : (7.50e-4 : ℝ) < Tp_max ∧ Tp_max < 7.52e-4 := by
  unfold Tp_max mn mp me'; constructor <;> norm_num

/-! ## Lifetime measurements -/
axiom tau_bottle : ℝ
axiom tau_bottle_bar : (pm 877.82 0.30).mem tau_bottle
axiom tau_beam : ℝ
axiom tau_beam_bar : (pm 887.7 2.3).mem tau_beam

theorem beam_bottle_disjoint : tau_bottle + 7 < tau_beam := by
  obtain ⟨_, h2⟩ := tau_bottle_bar
  obtain ⟨h3, _⟩ := tau_beam_bar
  simp only [pm] at h2 h3
  linarith

/-- (887.7 - 877.82)² compared with n² (1.2² + 1.9² + 0.22² + 0.20²) for n = 4 and 5. -/
theorem discrepancy_between_4_and_5_sigma :
    (4 : ℝ) ^ 2 * (1.2 ^ 2 + 1.9 ^ 2 + 0.22 ^ 2 + 0.20 ^ 2) < (887.7 - 877.82) ^ 2 ∧
    (887.7 - 877.82 : ℝ) ^ 2 < 5 ^ 2 * (1.2 ^ 2 + 1.9 ^ 2 + 0.22 ^ 2 + 0.20 ^ 2) := by
  constructor <;> norm_num

/-! ## Standard-Model lifetime -/
axiom gA : ℝ
axiom gA_bar : (pm 1.27641 0.00056).mem gA
axiom Vud : ℝ
axiom Vud_bar : (pm 0.97373 0.00031).mem Vud
/-- Theory constant (radiative corrections), with its theory uncertainty. -/
axiom Kcms : ℝ
axiom Kcms_bar : (pm 4908.6 1.9).mem Kcms

noncomputable def tauSM : ℝ := Kcms / (Vud ^ 2 * (1 + 3 * gA ^ 2))

theorem den_bounds :
    (0.97342 : ℝ) ^ 2 * (1 + 3 * 1.27585 ^ 2) ≤ Vud ^ 2 * (1 + 3 * gA ^ 2) ∧
    Vud ^ 2 * (1 + 3 * gA ^ 2) ≤ (0.97404 : ℝ) ^ 2 * (1 + 3 * 1.27697 ^ 2) := by
  obtain ⟨v1, v2⟩ := Vud_bar
  obtain ⟨g1, g2⟩ := gA_bar
  simp only [pm] at v1 v2 g1 g2
  have a1 : (0.97342 : ℝ) ^ 2 ≤ Vud ^ 2 := by nlinarith
  have a2 : Vud ^ 2 ≤ (0.97404 : ℝ) ^ 2 := by nlinarith
  have b1 : (1 : ℝ) + 3 * 1.27585 ^ 2 ≤ 1 + 3 * gA ^ 2 := by nlinarith
  have b2 : (1 : ℝ) + 3 * gA ^ 2 ≤ 1 + 3 * 1.27697 ^ 2 := by nlinarith
  constructor
  · exact mul_le_mul a1 b1 (by norm_num) (by positivity)
  · exact mul_le_mul a2 b2 (by positivity) (by norm_num)

theorem sm_lifetime_bounds : (877.6 : ℝ) < tauSM ∧ tauSM < 881.0 := by
  obtain ⟨d1, d2⟩ := den_bounds
  obtain ⟨k1, k2⟩ := Kcms_bar
  simp only [pm] at k1 k2
  have hpos : (0 : ℝ) < Vud ^ 2 * (1 + 3 * gA ^ 2) := lt_of_lt_of_le (by norm_num) d1
  unfold tauSM
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

theorem sm_excludes_beam : tauSM < tau_beam := by
  obtain ⟨_, s2⟩ := sm_lifetime_bounds
  obtain ⟨h3, _⟩ := tau_beam_bar
  simp only [pm] at h3
  linarith

theorem sm_near_bottle : |tauSM - tau_bottle| < 3.6 := by
  obtain ⟨s1, s2⟩ := sm_lifetime_bounds
  obtain ⟨h1, h2⟩ := tau_bottle_bar
  simp only [pm] at h1 h2
  rw [abs_lt]; constructor <;> linarith

/-- `ħ / (G_F² m_e⁵ f (1 + RC))` in seconds (ħ in GeV s, G_F in GeV⁻², m_e in GeV). -/
noncomputable def C0 : ℝ :=
  6.582119569e-25 / ((1.1663788e-5) ^ 2 * (0.51099895e-3) ^ 5 * 1.6887 * (1 + 0.03886))

theorem C0_bounds : (79.1 : ℝ) < C0 ∧ C0 < 79.2 := by
  unfold C0; constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

theorem cms_constant_bounds : (4900 : ℝ) < 2 * Real.pi ^ 3 * C0 ∧ 2 * Real.pi ^ 3 * C0 < 4920 := by
  have hp1 := Real.pi_gt_d4
  have hp2 := Real.pi_lt_d4
  obtain ⟨c1, c2⟩ := C0_bounds
  have h3a : (3.1415 : ℝ) ^ 3 < Real.pi ^ 3 := by
    have := Real.pi_pos
    nlinarith [mul_pos this this]
  have h3b : Real.pi ^ 3 < (3.1416 : ℝ) ^ 3 := by
    have := Real.pi_pos
    nlinarith [mul_pos this this]
  have m1 : (3.1415 : ℝ) ^ 3 * 79.1 < Real.pi ^ 3 * C0 :=
    mul_lt_mul'' h3a c1 (by norm_num) (by norm_num)
  have m2 : Real.pi ^ 3 * C0 < (3.1416 : ℝ) ^ 3 * 79.2 :=
    mul_lt_mul'' h3b c2 (by positivity) (by linarith)
  constructor
  · nlinarith
  · nlinarith

/-! ## Ultracold neutrons -/
/-- m_n g in neV per metre. -/
theorem mg_bounds :
    (102.5 : ℝ) < 1.67492749804e-27 * 9.80665 / 1.602176634e-19 * 1e9 ∧
    (1.67492749804e-27 : ℝ) * 9.80665 / 1.602176634e-19 * 1e9 < 102.55 := by
  constructor <;> norm_num

/-- `2ħ² N b / (m_n e) · 10⁹` for ⁵⁸Ni (N = 9.14e28 m⁻³, b = 14.4 fm); times π gives V_F in neV. -/
noncomputable def C1 : ℝ :=
  2 * (1.054571817e-34) ^ 2 * 9.14e28 * 14.4e-15 / (1.67492749804e-27 * 1.602176634e-19) * 1e9

theorem C1_bounds : (109.0 : ℝ) < C1 ∧ C1 < 109.2 := by
  unfold C1; constructor <;> norm_num

theorem fermi_potential_Ni58 : (342 : ℝ) < Real.pi * C1 ∧ Real.pi * C1 < 344 := by
  have hp1 := Real.pi_gt_d4
  have hp2 := Real.pi_lt_d4
  obtain ⟨c1, c2⟩ := C1_bounds
  constructor <;> nlinarith

/-- Speed squared of a neutron with kinetic energy 343 neV, (m/s)². -/
theorem ucn_speed_sq :
    (64 : ℝ) < 2 * 343e-9 * 1.602176634e-19 / 1.67492749804e-27 ∧
    (2 : ℝ) * 343e-9 * 1.602176634e-19 / 1.67492749804e-27 < 67.3 := by
  constructor <;> norm_num

end WikiPhysics.FreeNeutron
