import WikiPhysics.Basic

/-!
# Magnetic susceptibility — סוספטיביליות מגנטית

* `larmor_moment`: current × area = −Ze²⟨r²⟩B/(6m).
* `curie_weiss`: M = (C/T)(H + λM) gives M = C H/(T − λC); `apparent`: M = χ(H₀ − N M) gives M = χH₀/(1 + Nχ).
* `spin_sum_*`: Σ m² = S(S+1)(2S+1)/3 for S = 1/2, 1, 3/2.
* `gouy`: the force on a water column.

**Experimental axioms** (volume susceptibilities at 20 °C, SI): helium at 1 atm, −9.85e-10 ± 0.05e-10, and oxygen at its partial
pressure 0.209 atm, 3.73e-7 ± 0.03e-7. The central values are tabulated handbook values; both bars are OURS.
`helium_within_error_bar`: Langevin's formula with ⟨r²⟩ = 1.1935 a₀² per electron. `oxygen_within_error_bar`: Curie's law with
S = 1, g = 2. `paired_oxygen_excluded`: without unpaired electrons the susceptibility would not be positive.
μ₀, a₀, m_e and μ_B are entered as rounded decimals.

**Not checked:** Larmor's theorem, the helium wave function that gives ⟨r²⟩, the Pauli susceptibility derivation.
-/

namespace WikiPhysics.MagneticSusceptibility

noncomputable section

theorem larmor_moment (Z q m B r2 : ℝ) (hm : m ≠ 0) :
    (-(Z * q ^ 2 * B / (4 * Real.pi * m))) * (Real.pi * (2 / 3 * r2)) = -(Z * q ^ 2 * r2 / (6 * m)) * B := by
  have hp := Real.pi_ne_zero
  first | (field_simp; ring) | field_simp

theorem curie_weiss (C T l H M : ℝ) (hT : T ≠ 0) (hd : T - l * C ≠ 0) (h : M = C / T * (H + l * M)) :
    M = C * H / (T - l * C) := by
  rw [eq_div_iff hd]
  have h2 : M * T = C * (H + l * M) := by
    have h3 : C / T * (H + l * M) * T = C * (H + l * M) := by field_simp
    rw [← h] at h3
    exact h3
  linarith

theorem apparent (x N H M : ℝ) (hd : 1 + N * x ≠ 0) (h : M = x * (H - N * M)) : M = x * H / (1 + N * x) := by
  rw [eq_div_iff hd]; linarith

theorem sphere_1000 : |1000 / (1 + 1 / 3 * 1000) - (2.991 : ℝ)| < 0.001 := by
  rw [abs_lt]; constructor <;> norm_num

theorem spin_sums : ((1 / 2 : ℚ) ^ 2 + (1 / 2) ^ 2 = 1 / 2 * (3 / 2) * 2 / 3) ∧ ((1 : ℚ) ^ 2 + 0 + 1 ^ 2 = 1 * 2 * 3 / 3) ∧
    (2 * (3 / 2 : ℚ) ^ 2 + 2 * (1 / 2) ^ 2 = 3 / 2 * (5 / 2) * 4 / 3) := by norm_num

theorem gouy : |9.035e-6 * 1e-4 / (2 * 1.256637e-6) - (3.6e-4 : ℝ)| < 1e-6 := by
  rw [abs_lt]; constructor <;> norm_num

def mu0 : ℝ := 1.256637e-6
def a0 : ℝ := 5.29177e-11
def me : ℝ := 9.10938e-31
def muB : ℝ := 9.27401e-24
/-- number density of an ideal gas at 20 °C and 1 atm -/
def nGas : ℝ := 101325 / (kB * 293.15)

def chiHe : ℝ := -(mu0 * nGas * 2 * e ^ 2 * (1.1935 * a0 ^ 2) / (6 * me))
def chiO2 : ℝ := mu0 * (0.209 * nGas) * 8 * muB ^ 2 / (3 * kB * 293.15)

axiom chi_He : ℝ
/-- −9.85e-10 ± 0.05e-10 (table value, our bar) -/
axiom chi_He_bar : (pm (-9.85e-10) 0.05e-10).mem chi_He
axiom chi_O2 : ℝ
/-- 3.73e-7 ± 0.03e-7 at 0.209 atm (table value, our bar) -/
axiom chi_O2_bar : (pm 3.73e-7 0.03e-7).mem chi_O2

theorem helium_within_error_bar : (pm (-9.85e-10) 0.05e-10).mem chiHe := by
  unfold chiHe nGas mu0 a0 me e kB; constructor <;> norm_num [pm]

theorem oxygen_within_error_bar : (pm 3.73e-7 0.03e-7).mem chiO2 := by
  unfold chiO2 nGas mu0 muB kB; constructor <;> norm_num [pm]

theorem paired_oxygen_excluded : 0 < chi_O2 := by
  obtain ⟨a, _⟩ := chi_O2_bar
  have h0 : (0 : ℝ) < 3.73e-7 - 0.03e-7 := by norm_num
  exact lt_of_lt_of_le h0 a

end

end WikiPhysics.MagneticSusceptibility
