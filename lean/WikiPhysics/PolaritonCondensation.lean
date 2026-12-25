import WikiPhysics.Basic

/-!
# Bose–Einstein condensation of polaritons (עיבוי בוז–איינשטיין של פולריטונים)

**No experimental axiom**: the article's numbers (cavity photon mass, degeneracy
temperature, sound speed) are evaluations for typical GaAs parameters, not
comparisons with a specific published measurement with an error bar.

Exact checks of the coupled-oscillator (strong coupling) model:
* the polariton energies `(E_c+E_x)/2 ± ½√((E_c−E_x)² + Ω²)` solve the
  characteristic equation `(E−E_c)(E−E_x) − Ω²/4 = 0`;
* the splitting is never smaller than the Rabi splitting Ω (anticrossing);
* the Hopfield coefficients `|X|² = ½(1 + δ/√(δ²+Ω²))` and `|C|² = 1 − |X|²` are
  in [0, 1] and both equal ½ at zero detuning;
* the cavity photon mass `n²E/c²` for E = 1.6 eV, n = 3.5 is between
  3.8·10⁻⁵ and 3.9·10⁻⁵ electron masses.
-/

namespace WikiPhysics.PolaritonCondensation

open WikiPhysics

noncomputable def ePol (Ec Ex Ω : ℝ) (s : ℝ) : ℝ :=
  (Ec + Ex) / 2 + s / 2 * Real.sqrt ((Ec - Ex) ^ 2 + Ω ^ 2)

/-- Both branches (`s = ±1`) solve the characteristic equation. -/
theorem char_eq (Ec Ex Ω s : ℝ) (hs : s ^ 2 = 1) :
    (ePol Ec Ex Ω s - Ec) * (ePol Ec Ex Ω s - Ex) - Ω ^ 2 / 4 = 0 := by
  unfold ePol
  have h := Real.sq_sqrt (show (0:ℝ) ≤ (Ec - Ex) ^ 2 + Ω ^ 2 by positivity)
  set r := Real.sqrt ((Ec - Ex) ^ 2 + Ω ^ 2)
  linear_combination (s ^ 2 / 4) * h + (((Ec - Ex) ^ 2 + Ω ^ 2) / 4) * hs

/-- Anticrossing: `E_UP − E_LP ≥ Ω`. -/
theorem anticrossing (Ec Ex Ω : ℝ) (hΩ : 0 ≤ Ω) : Ω ≤ ePol Ec Ex Ω 1 - ePol Ec Ex Ω (-1) := by
  unfold ePol
  have : Ω ≤ Real.sqrt ((Ec - Ex) ^ 2 + Ω ^ 2) := by
    rw [Real.le_sqrt hΩ (by positivity)]; nlinarith [sq_nonneg (Ec - Ex)]
  linarith

noncomputable def X2 (δ Ω : ℝ) : ℝ := (1 + δ / Real.sqrt (δ ^ 2 + Ω ^ 2)) / 2

theorem hopfield_bounds (δ Ω : ℝ) (hΩ : 0 < Ω) : 0 ≤ X2 δ Ω ∧ X2 δ Ω ≤ 1 := by
  have hs : 0 < Real.sqrt (δ ^ 2 + Ω ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hb : |δ| ≤ Real.sqrt (δ ^ 2 + Ω ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
  have h1 : -1 ≤ δ / Real.sqrt (δ ^ 2 + Ω ^ 2) := by
    rw [le_div_iff₀ hs]; nlinarith [neg_abs_le δ]
  have h2 : δ / Real.sqrt (δ ^ 2 + Ω ^ 2) ≤ 1 := by
    rw [div_le_iff₀ hs]; nlinarith [le_abs_self δ]
  unfold X2; constructor <;> linarith

theorem hopfield_zero_detuning (Ω : ℝ) : X2 0 Ω = 1 / 2 ∧ 1 - X2 0 Ω = 1 / 2 := by
  unfold X2; simp; norm_num

/-- Cavity photon mass `n²E/c²` with E = 1.6 eV, n = 3.5, in units of `m_e`. -/
theorem cavity_mass :
    (3.8e-5:ℝ) * m_e < 3.5 ^ 2 * (1.6 * e) / c ^ 2 ∧ 3.5 ^ 2 * (1.6 * e) / c ^ 2 < 3.9e-5 * m_e := by
  obtain ⟨m1, m2⟩ := m_e_bar
  unfold e c
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith

end WikiPhysics.PolaritonCondensation
