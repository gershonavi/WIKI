import WikiPhysics.Basic

/-!
# Chemical potential — פוטנציאל כימי

* Experimental axiom: the cryoscopic constant of water, 1.86 K kg/mol with a bar of 0.01 that is OURS.
  `cryoscopic_within_error_bar`: R T_m² M/ΔH is inside (ΔH = 6010 J/mol is a literature input).
* `flow`: dS = (μ₁ − μ₂)/T · dN is positive when dN > 0 and μ₁ > μ₂.
* `argon_density`: nλ³ with λ³ from h²/(2πmkT), squared to avoid roots. `ice`, `osmotic`, `desalination`: numbers.
* `equilibrium`: K = 4a²/(1 − a²) gives a² = K/(4 + K). `nitrogen_oxide`: a between 0.188 and 0.190 for K = 0.148.
* `bose_positive`: e^{(ε−μ)/kT} − 1 > 0 iff μ < ε. Exponentials and logarithms of the examples were evaluated numerically.
* `fick`: J = −(cD/kT) dμ/dx with dμ/dx = (kT/c) dc/dx gives Fick's law. `sugar`: the worked flux. `droplet`: 263 J/mol for a 10 nm drop.
* `mulliken`: rounded ionisation energies and electron affinities of Cl and Na (from memory). `activity`: 0.75/0.82 for saturated salt water (rounded, from memory).
-/

namespace WikiPhysics.ChemicalPotentialBasics

noncomputable section

theorem flow (m1 m2 T dN : ℝ) (hT : 0 < T) (hN : 0 < dN) (h : m2 < m1) : 0 < (m1 - m2) / T * dN := by
  have : 0 < m1 - m2 := by linarith
  positivity

/-- (nλ³)² = n² (h²/(2πmkT))³ for argon at 300 K and 1 atm. -/
theorem argon_density : (9.8e-8 : ℝ) ^ 2 < (101325 / (kB * 300)) ^ 2 * (h ^ 2 / (2 * 3.14159 * (39.948 * 1.66054e-27) * kB * 300)) ^ 3 ∧
    (101325 / (kB * 300)) ^ 2 * (h ^ 2 / (2 * 3.14159 * (39.948 * 1.66054e-27) * kB * 300)) ^ 3 < (1e-7 : ℝ) ^ 2 := by
  unfold kB h; constructor <;> norm_num

theorem ice : (109.9 : ℝ) < 6010 - 268.15 * (6010 / 273.15) ∧ 6010 - 268.15 * (6010 / 273.15) < (110.1 : ℝ) := by
  constructor <;> norm_num

/-- Measured cryoscopic constant of water, K kg/mol. -/
axiom Kf : ℝ
/-- 1.86 ± 0.01 (our bar). -/
axiom Kf_bar : 1.85 ≤ Kf ∧ Kf ≤ 1.87

def KfTheory : ℝ := R * 273.15 ^ 2 / 6010 * 0.018015

theorem cryoscopic_within_error_bar : 1.85 ≤ KfTheory ∧ KfTheory ≤ 1.87 ∧ |KfTheory - Kf| ≤ 0.02 := by
  obtain ⟨h1, h2⟩ := Kf_bar
  have a : (1.85 : ℝ) ≤ KfTheory := by unfold KfTheory R kB NA; norm_num
  have b : KfTheory ≤ (1.87 : ℝ) := by unfold KfTheory R kB NA; norm_num
  refine ⟨a, b, ?_⟩
  rw [abs_le]; constructor <;> linarith

theorem osmotic : (29.7e5 : ℝ) < 1200 * R * 298.15 ∧ 1200 * R * 298.15 < (29.8e5 : ℝ) := by
  unfold R kB NA; constructor <;> norm_num

theorem desalination : (0.82 : ℝ) < 1200 * R * 298.15 / 3.6e6 ∧ 1200 * R * 298.15 / 3.6e6 < (0.83 : ℝ) := by
  unfold R kB NA; constructor <;> norm_num

theorem equilibrium (K a : ℝ) (ha : 1 - a ^ 2 ≠ 0) (hK : 4 + K ≠ 0) (h : K = 4 * a ^ 2 / (1 - a ^ 2)) :
    a ^ 2 = K / (4 + K) := by
  rw [eq_div_iff ha] at h
  rw [eq_div_iff hK]
  linear_combination -h

theorem nitrogen_oxide : (0.188 : ℝ) ^ 2 < 0.148 / (4 + 0.148) ∧ 0.148 / (4 + 0.148) < (0.19 : ℝ) ^ 2 := by
  constructor <;> norm_num

theorem bose_positive (ε μ kT : ℝ) (hk : 0 < kT) : 0 < Real.exp ((ε - μ) / kT) - 1 ↔ μ < ε := by
  rw [sub_pos, Real.one_lt_exp_iff, div_pos_iff_of_pos_right hk, sub_pos]

theorem fick (c D kT gc : ℝ) (hc : c ≠ 0) (hT : kT ≠ 0) : -(c * D / kT) * (kT / c * gc) = -D * gc := by
  first | (field_simp; done) | (field_simp; ring)

theorem sugar : (5e-10 : ℝ) * (100 / 0.01) = 5e-6 ∧ |(1 / (5e-6 * 1e-4) / 3.156e7 : ℝ) - 63| < 1 := by
  constructor
  · norm_num
  · rw [abs_lt]; constructor <;> norm_num

theorem fugacity_exponent : |(-1.03e-4 * 1e6 / (8.314 * 300) : ℝ) - (-0.0413)| < 0.0001 := by
  rw [abs_lt]; constructor <;> norm_num

theorem activity : |(0.75 / 0.82 : ℝ) - 0.92| < 0.01 := by rw [abs_lt]; constructor <;> norm_num

theorem droplet : |(1.805e-5 * (2 * 0.0728 / 1e-8) : ℝ) - 263| < 1 := by rw [abs_lt]; constructor <;> norm_num

theorem mulliken : (-(13.0 + 3.6) / 2 : ℝ) = -8.3 ∧ (-(5.1 + 0.5) / 2 : ℝ) = -2.8 := by constructor <;> norm_num

end

end WikiPhysics.ChemicalPotentialBasics
