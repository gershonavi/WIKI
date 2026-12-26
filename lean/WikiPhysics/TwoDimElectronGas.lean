import WikiPhysics.Basic

/-!
# Two-dimensional electron gas — גז אלקטרונים דו-ממדי

Exact checks of the derivations in the article:
* `count_states`: 2 spins × (π k_F²)/(2π)² = k_F²/(2π), i.e. `n = k_F²/(2π)`;
* `fermi_energy`: with ħ = h/(2π) and k_F² = 2πn, `ħ²k_F²/(2m) = h² n/(4π m)` (= πħ²n/m);
* `dos_const`: `n(E) = 4π m E/h²` has the constant derivative `4π m/h²` (= m/(πħ²)):
  the 2D density of states does not depend on energy;
* `mean_free_path`: `v_F τ = (ħ k_F/m)(μ m/e) = ħ k_F μ/e`;
* `well_level`: `ħ²π²/(2 m L²) = h²/(8 m L²)` for the infinite square well;
* numbers with exact SI constants: `vonKlitzing` (h/e² ∈ (25812.807, 25812.808) Ω),
  `filling_example` (n = 3·10¹⁵ m⁻², B = 6.2 T gives ν ∈ (2.00, 2.01)),
  `sdh_period` (Δ(1/B) = 2e/(hn) ∈ (0.1611, 0.1613) T⁻¹),
  `sheet_resistance` (1/(n e μ) for μ = 100 m²/(V s) ∈ (20.80, 20.81) Ω).

**Experimental axiom (our bar).** The conduction-band effective mass of GaAs,
`m*/m_e ∈ [0.0665, 0.0675]`: a bar chosen by us around the commonly quoted value ≈ 0.067.
With it and the CODATA 2022 bar on `m_e` (from `WikiPhysics.Basic`) we prove
`EF_bounds`: for n = 3·10¹¹ cm⁻² the Fermi energy lies in (10.6, 10.85) meV, and
`E1_bounds`: the ground level of an infinite 10 nm well lies in (55.5, 56.7) meV.
These propagate the input bar; no separate measurement is compared.
-/

namespace WikiPhysics.TwoDimElectronGas

noncomputable section

open Real

theorem count_states (kF : ℝ) : 2 * (π * kF ^ 2) / (2 * π) ^ 2 = kF ^ 2 / (2 * π) := by
  have hp : π ≠ 0 := Real.pi_pos.ne'
  first | (field_simp; ring) | field_simp

theorem fermi_energy (hh m n : ℝ) (hm : m ≠ 0) :
    (hh / (2 * π)) ^ 2 * (2 * π * n) / (2 * m) = hh ^ 2 * n / (4 * π * m) := by
  have hp : π ≠ 0 := Real.pi_pos.ne'
  first | (field_simp; ring) | field_simp

theorem dos_const (m hh E : ℝ) :
    HasDerivAt (fun E => 4 * π * m * E / hh ^ 2) (4 * π * m / hh ^ 2) E := by
  have := ((hasDerivAt_id' E).const_mul (4 * π * m)).div_const (hh ^ 2)
  simpa using this

theorem mean_free_path (hbar kF m μ q : ℝ) (hm : m ≠ 0) (hq : q ≠ 0) :
    (hbar * kF / m) * (μ * m / q) = hbar * kF * μ / q := by
  first | (field_simp; ring) | field_simp

theorem well_level (hh m L : ℝ) (hm : m ≠ 0) (hL : L ≠ 0) :
    (hh / (2 * π)) ^ 2 * π ^ 2 / (2 * m * L ^ 2) = hh ^ 2 / (8 * m * L ^ 2) := by
  have hp : π ≠ 0 := Real.pi_pos.ne'
  first | (field_simp; ring) | field_simp

theorem vonKlitzing : (25812.807 : ℝ) < h / e ^ 2 ∧ h / e ^ 2 < 25812.808 := by
  unfold h e
  norm_num

theorem filling_example : (2.00 : ℝ) < 3e15 * h / (e * 6.2) ∧ 3e15 * h / (e * 6.2) < 2.01 := by
  unfold h e
  norm_num

theorem sdh_period : (0.1611 : ℝ) < 2 * e / (h * 3e15) ∧ 2 * e / (h * 3e15) < 0.1613 := by
  unfold h e
  norm_num

theorem sheet_resistance : (20.80 : ℝ) < 1 / (3e15 * e * 100) ∧ 1 / (3e15 * e * 100) < 20.81 := by
  unfold e
  norm_num

/-- Effective mass of conduction electrons in GaAs, in units of m_e. -/
axiom mstar : ℝ
/-- Our bar around the commonly quoted 0.067. -/
axiom mstar_bar : (0.0665 : ℝ) ≤ mstar ∧ mstar ≤ 0.0675

lemma X_bounds :
    (3.1415 : ℝ) * 0.0665 * 9.1093837111e-31 ≤ π * mstar * m_e ∧
    π * mstar * m_e ≤ (3.1416 : ℝ) * 0.0675 * 9.1093837167e-31 := by
  have hm := mstar_bar
  have hm0 : 0 ≤ mstar := by linarith [hm.1]
  have hme := m_e_bar
  have hme0 := m_e_pos
  constructor
  · have h1 : (3.1415 : ℝ) * 0.0665 ≤ π * mstar :=
      mul_le_mul Real.pi_gt_d4.le hm.1 (by norm_num) Real.pi_pos.le
    exact mul_le_mul h1 hme.1 (by norm_num) (mul_nonneg Real.pi_pos.le hm0)
  · have h1 : π * mstar ≤ (3.1416 : ℝ) * 0.0675 :=
      mul_le_mul Real.pi_lt_d4.le hm.2 hm0 (by norm_num)
    exact mul_le_mul h1 hme.2 hme0.le (by norm_num)

/-- Fermi energy in meV for n = 3·10¹⁵ m⁻²: `h² n/(4π m* m_e)`, divided by `e`, times 1000. -/
def EF_meV : ℝ := h ^ 2 * 3e15 * 1000 / (4 * e) / (π * mstar * m_e)

theorem EF_bounds : (10.6 : ℝ) < EF_meV ∧ EF_meV < 10.85 := by
  obtain ⟨x1, x2⟩ := X_bounds
  have hX : 0 < π * mstar * m_e := lt_of_lt_of_le (by norm_num) x1
  unfold EF_meV
  constructor
  · rw [lt_div_iff₀ hX]
    unfold h e
    nlinarith
  · rw [div_lt_iff₀ hX]
    unfold h e
    nlinarith

/-- Ground level (meV) of an infinite well of width 10 nm: `h²/(8 m* m_e L²)`, over `e`, × 1000. -/
def E1_meV : ℝ := h ^ 2 * 1000 / (8 * (10e-9) ^ 2 * e) / (mstar * m_e)

theorem E1_bounds : (55.5 : ℝ) < E1_meV ∧ E1_meV < 56.7 := by
  have hm := mstar_bar
  have hm0 : 0 ≤ mstar := by linarith [hm.1]
  have hme := m_e_bar
  have y1 : (0.0665 : ℝ) * 9.1093837111e-31 ≤ mstar * m_e :=
    mul_le_mul hm.1 hme.1 (by norm_num) hm0
  have y2 : mstar * m_e ≤ (0.0675 : ℝ) * 9.1093837167e-31 :=
    mul_le_mul hm.2 hme.2 m_e_pos.le (by norm_num)
  have hY : 0 < mstar * m_e := lt_of_lt_of_le (by norm_num) y1
  unfold E1_meV
  constructor
  · rw [lt_div_iff₀ hY]
    unfold h e
    nlinarith
  · rw [div_lt_iff₀ hY]
    unfold h e
    nlinarith

end

end WikiPhysics.TwoDimElectronGas
