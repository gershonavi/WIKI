import WikiPhysics.Basic

/-!
# Isotopic invariance (אינווריאנטיות איזוטופית)

* **Experimental axioms.**
  - The ratio of the total cross sections `σ(π⁺p)/σ(π⁻p)` at the peak of the Δ(1232)
    resonance, `3.0`. The bar `±0.3` is **our** bar (read from memory of the standard
    total-cross-section plots, about 200 mb against about 70 mb), not a published value.
  - The binding-energy difference of the mirror nuclei `B(³H) − B(³He) = 0.76376 MeV`.
    The bar `±0.001 MeV` is **our** bar (from memory of the atomic-mass tables; the
    published uncertainty is far smaller).
* **Theory.**
  - Isospin Clebsch–Gordan coefficients. If only the `I = 3/2` amplitude is present,
    `σ(π⁺p) ∝ 1` and `σ(π⁻p) = σ(π⁻p → π⁻p) + σ(π⁻p → π⁰n) ∝ (1/3)² + (√2/3)² = 1/3`, so the
    ratio is `3`: `delta_ratio_within_error_bar`. An `I = 1/2` resonance cannot be formed
    in `π⁺p` (ratio `0`), which `isospin_half_outside_error_bar` excludes.
  - `deuteron_pion_ratio`: `σ(pp → dπ⁺)/σ(np → dπ⁰) = 1/(1/√2)² = 2`.
  - Mass bookkeeping: `B(³H) − B(³He) = (m_n − m_p − m_e)c² + B_H − Q_β(³H)` with
    `m_n − m_p = 1.29333236 MeV`, `m_e = 0.51099895 MeV`, `B_H = 13.6 eV`,
    `Q_β = 18.592 keV` (inputs, values from memory). `mirror_within_error_bar` checks
    that this reproduces the axiom.
  - Coulomb energy of a uniformly charged sphere with two protons,
    `E_C = (6/5) αħc / R`, `R = √(5/3) r_rms`, `r_rms(³He) = 1.97 fm`, `αħc = 1.439964 MeV fm`
    (inputs). `coulomb_bounds` gives `0.677 < E_C < 0.682 MeV`; `coulomb_below_error_bar`
    proves that this lies more than 0.08 MeV below the measured difference. This is a
    statement about this simple model only: the residual is attributed in the literature
    to charge-symmetry breaking of the nuclear force and to finer Coulomb effects, which
    are not modelled here.
* **Arithmetic.** Virtual-state energies `ħ²/(m_N a²)` for `a_np = −23.74 fm` and
  `a_pp = −17.3 fm` (with `ħ²/m_N = 41.47 MeV fm²`), and the square-well estimate of the
  relative strength difference `20 (1/19.8 − 1/26.24)/π²` between the np and pp
  singlet potentials (a model, `R = 2.5 fm`).
-/

namespace WikiPhysics.IsotopicInvariance
open WikiPhysics Real

/-! ## Δ(1232): only the I = 3/2 amplitude -/

/-- `⟨3/2, −1/2 | π⁻ p⟩ = √(1/3)`. -/
noncomputable def c1 : ℝ := Real.sqrt (1 / 3)
/-- `⟨3/2, −1/2 | π⁰ n⟩ = √(2/3)`. -/
noncomputable def c2 : ℝ := Real.sqrt (2 / 3)

/-- `σ(π⁻p)_total / |M₃/₂|²`: elastic `c1⁴` plus charge exchange `c1² c2²`. -/
noncomputable def sigmaMinus : ℝ := c1 ^ 4 + c1 ^ 2 * c2 ^ 2

theorem c1_sq : c1 ^ 2 = 1 / 3 := Real.sq_sqrt (by norm_num)
theorem c2_sq : c2 ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)

theorem sigmaMinus_eq : sigmaMinus = 1 / 3 := by
  unfold sigmaMinus
  rw [show c1 ^ 4 = (c1 ^ 2) ^ 2 by ring, c1_sq, c2_sq]
  norm_num

/-- Elastic : charge exchange = 1 : 2 in π⁻p at the Δ. -/
theorem elastic_to_cex : c1 ^ 4 / (c1 ^ 2 * c2 ^ 2) = 1 / 2 := by
  rw [show c1 ^ 4 = (c1 ^ 2) ^ 2 by ring, c1_sq, c2_sq]
  norm_num

/-- Isospin prediction for `σ(π⁺p)/σ(π⁻p)` at the Δ peak (`σ(π⁺p) ∝ 1`). -/
noncomputable def ratioPred : ℝ := 1 / sigmaMinus

theorem ratioPred_eq : ratioPred = 3 := by
  unfold ratioPred; rw [sigmaMinus_eq]; norm_num

/-- Measured ratio at the Δ peak. -/
axiom ratioMeas : ℝ
/-- Our bar: `3.0 ± 0.3`. -/
axiom ratioMeas_bar : (pm 3.0 0.3).mem ratioMeas

theorem delta_ratio_within_error_bar : |ratioPred - ratioMeas| ≤ 0.3 := by
  obtain ⟨h1, h2⟩ := ratioMeas_bar
  simp only [pm] at h1 h2
  rw [ratioPred_eq, abs_le]; constructor <;> linarith

/-- An `I = 1/2` Δ would give ratio `0`; the measurement excludes it (by more than 2). -/
theorem isospin_half_outside_error_bar : (0 : ℝ) + 2 < ratioMeas := by
  obtain ⟨h1, _⟩ := ratioMeas_bar
  simp only [pm] at h1
  linarith

/-- Charge-independence without isospin structure ("all charge states equal", ratio 1)
is also excluded. -/
theorem equal_outside_error_bar : (1 : ℝ) < ratioMeas := by
  obtain ⟨h1, _⟩ := ratioMeas_bar
  simp only [pm] at h1
  linarith

/-- `|np⟩ = (|1,0⟩ + |0,0⟩)/√2`; the `dπ` final state has `I = 1`, so
`σ(pp → dπ⁺)/σ(np → dπ⁰) = 1/(1/√2)² = 2`. -/
theorem deuteron_pion_ratio : 1 / (Real.sqrt (1 / 2)) ^ 2 = (2 : ℝ) := by
  rw [Real.sq_sqrt (by norm_num)]; norm_num

/-! ## Mirror nuclei ³H and ³He -/

/-- Measured `B(³H) − B(³He)`, MeV. -/
axiom dBmeas : ℝ
/-- Our bar: `0.76376 ± 0.001 MeV`. -/
axiom dBmeas_bar : (pm 0.76376 0.001).mem dBmeas

/-- `(m_n − m_p − m_e) c² + B_H − Q_β`, MeV. -/
noncomputable def dBpred : ℝ := 1.29333236 - 0.51099895 + 0.0000136 - 0.018592

theorem mirror_within_error_bar : |dBpred - dBmeas| ≤ 0.0011 := by
  obtain ⟨h1, h2⟩ := dBmeas_bar
  simp only [pm] at h1 h2
  unfold dBpred
  rw [abs_le]; constructor <;> linarith

/-- Uniform-sphere Coulomb energy of two protons, `(6/5) αħc / (√(5/3) r_rms)`, MeV. -/
noncomputable def Ecoul : ℝ := 6 / 5 * 1.439964 / (Real.sqrt (5 / 3) * 1.97)

theorem sqrt53_bounds : (1.29099 : ℝ) < Real.sqrt (5 / 3) ∧ Real.sqrt (5 / 3) < 1.29100 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem coulomb_bounds : (0.677 : ℝ) < Ecoul ∧ Ecoul < 0.682 := by
  obtain ⟨s1, s2⟩ := sqrt53_bounds
  unfold Ecoul
  constructor
  · rw [lt_div_iff₀ (by nlinarith)]; nlinarith
  · rw [div_lt_iff₀ (by nlinarith)]; nlinarith

/-- The uniform-sphere Coulomb estimate falls short of the measured difference by more
than 80 keV (model statement; see the docstring). -/
theorem coulomb_below_error_bar : Ecoul + 0.08 < dBmeas := by
  obtain ⟨h1, _⟩ := dBmeas_bar
  obtain ⟨_, c2⟩ := coulomb_bounds
  simp only [pm] at h1
  linarith

/-- … but it accounts for more than 88 % of it. -/
theorem coulomb_fraction : 0.88 * dBmeas < Ecoul := by
  obtain ⟨_, h2⟩ := dBmeas_bar
  obtain ⟨c1', _⟩ := coulomb_bounds
  simp only [pm] at h2
  linarith

/-! ## Singlet scattering lengths -/

/-- Virtual-state energy `ħ²/(m_N a²)` for `a_np = −23.74 fm`: about 74 keV. -/
theorem virtual_np : (0.073 : ℝ) < 41.47 / 23.74 ^ 2 ∧ 41.47 / 23.74 ^ 2 < (0.074 : ℝ) := by
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

/-- … and for `a_pp = −17.3 fm`: about 139 keV. -/
theorem virtual_pp : (0.138 : ℝ) < 41.47 / 17.3 ^ 2 ∧ 41.47 / 17.3 ^ 2 < (0.139 : ℝ) := by
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

/-- Square-well model (`R = 2.5 fm`, `1 − g ≈ 8R/(π²(R − a))`): the np and pp singlet
strengths differ by `g_np − g_pp = 20 (1/19.8 − 1/26.24)/π²`, between 2.4 % and 2.6 %. -/
theorem strength_difference :
    (0.024 : ℝ) < 20 * (1 / 19.8 - 1 / 26.24) / π ^ 2 ∧
    20 * (1 / 19.8 - 1 / 26.24) / π ^ 2 < (0.026 : ℝ) := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have q1 : (9.869 : ℝ) < π ^ 2 := by nlinarith
  have q2 : π ^ 2 < (9.8697 : ℝ) := by nlinarith
  constructor
  · rw [lt_div_iff₀ (by nlinarith)]; linarith
  · rw [div_lt_iff₀ (by nlinarith)]; linarith

end WikiPhysics.IsotopicInvariance
