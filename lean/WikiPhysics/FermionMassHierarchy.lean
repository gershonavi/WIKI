import Mathlib

/-!
# Fermion mass hierarchy

Theory: m_f = y_f v / √2, so y_f = √2 m_f / v with v = 246.22 GeV.
Gatto–Sartori–Tonin: with a zero texture in the down sector, |V_us| ≈ √(m_d/m_s).

Experimental axioms (PDG): m_t = 172.57 ± 0.29 GeV, |V_us| = 0.2243 ± 0.0008.
The quark masses m_d = 4.70 MeV and m_s = 93.5 MeV enter as central values only
(their uncertainties are not propagated here).
-/

namespace WikiPhysics.FermionMassHierarchy

noncomputable section

def v : ℝ := 246.22

def yukawa (m : ℝ) : ℝ := Real.sqrt 2 * m / v

theorem sqrt2_bounds : 1.41421 < Real.sqrt 2 ∧ Real.sqrt 2 < 1.41422 := by
  constructor
  · rw [show (1.41421 : ℝ) = Real.sqrt (1.41421 ^ 2) by rw [Real.sqrt_sq]; norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [show (1.41422 : ℝ) = Real.sqrt (1.41422 ^ 2) by rw [Real.sqrt_sq]; norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- measured top mass (GeV) -/
axiom mt : ℝ
axiom mt_bar : 172.28 ≤ mt ∧ mt ≤ 172.86

/-- the top Yukawa coupling is within 1.2% of 1 -/
theorem top_yukawa_within_error_bar : 0.989 < yukawa mt ∧ yukawa mt < 0.994 := by
  obtain ⟨s1, s2⟩ := sqrt2_bounds
  obtain ⟨m1, m2⟩ := mt_bar
  unfold yukawa v
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith

/-- electron Yukawa ≈ 2.94e-6, between λ^9 and λ^8 for λ = 0.225 -/
theorem electron_yukawa :
    (0.225 : ℝ) ^ 9 < yukawa 0.00051099895 ∧ yukawa 0.00051099895 < (0.225 : ℝ) ^ 8 := by
  obtain ⟨s1, s2⟩ := sqrt2_bounds
  unfold yukawa v
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith

/-- measured |V_us| -/
axiom Vus : ℝ
axiom Vus_bar : 0.2235 ≤ Vus ∧ Vus ≤ 0.2251

/-- Gatto–Sartori–Tonin: √(m_d/m_s) lies inside the |V_us| error bar -/
theorem GST_within_error_bar :
    0.2235 ≤ Real.sqrt (4.70 / 93.5) ∧ Real.sqrt (4.70 / 93.5) ≤ 0.2251 := by
  constructor
  · rw [show (0.2235 : ℝ) = Real.sqrt (0.2235 ^ 2) by rw [Real.sqrt_sq]; norm_num]
    exact Real.sqrt_le_sqrt (by norm_num)
  · rw [show (0.2251 : ℝ) = Real.sqrt (0.2251 ^ 2) by rw [Real.sqrt_sq]; norm_num]
    exact Real.sqrt_le_sqrt (by norm_num)

/-- eigenvalues of the zero texture [[0,a],[a,b]] satisfy μ^2 - b μ - a^2 = 0 -/
theorem texture_charpoly (a b μ : ℝ) :
    (0 - μ) * (b - μ) - a * a = μ ^ 2 - b * μ - a ^ 2 := by ring

/-- seesaw scale for y = 1, m_ν = 0.05 eV: M = v^2/(2 m_ν) ≈ 6e14 GeV -/
theorem seesaw_scale : 6.0e14 < v ^ 2 / (2 * 5e-11) ∧ v ^ 2 / (2 * 5e-11) < 6.1e14 := by
  unfold v; constructor <;> norm_num

end

end WikiPhysics.FermionMassHierarchy
