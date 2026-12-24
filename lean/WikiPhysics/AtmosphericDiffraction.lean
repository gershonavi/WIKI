import WikiPhysics.Basic

/-!
# Atmospheric diffraction — ionospheric plasma frequency, coronae and noise barriers

* Experimental axioms (CODATA 2018): vacuum permittivity ε₀ = (8.8541878128 ± 0.0000000013) × 10⁻¹²
  F/m and electron mass mₑ = (9.1093837015 ± 0.0000000028) × 10⁻³¹ kg; the elementary charge
  e = 1.602176634 × 10⁻¹⁹ C is exact.
* Theory: plasma frequency f_p = (1/2π)√(n e²/(ε₀ mₑ)) = k √n with k² = e²/(4π² ε₀ mₑ).
  Propagated: k² ∈ [80.61, 80.63] Hz² m³ (the π bounds dominate the width); the handbook
  coefficient k = 8.979 is within. Propagation only.
* Arithmetic for the examples: an F2-layer critical frequency of 10 MHz needs n = f²/k² ≈ 1.24 ×
  10¹² m⁻³; corona first dark ring 1.22 λ/d for λ = 550 nm, d = 20 μm is 0.03355 rad; Maekawa
  Fresnel number 2δ/λ for δ = 0.5 m at 500 Hz is ≈ 1.457.
-/

namespace WikiPhysics.AtmosphericDiffraction

def eps0 : Bar := ⟨8.8541878128e-12 - 0.0000000013e-12, 8.8541878128e-12 + 0.0000000013e-12⟩
def eMass : Bar := ⟨9.1093837015e-31 - 0.0000000028e-31, 9.1093837015e-31 + 0.0000000028e-31⟩

axiom ε₀ : ℝ
axiom ε₀_measured : eps0.mem ε₀
axiom mₑ : ℝ
axiom mₑ_measured : eMass.mem mₑ

noncomputable def kSq (ε m : ℝ) : ℝ := (1.602176634e-19) ^ 2 / (4 * Real.pi ^ 2 * ε * m)

theorem kSq_within (ε m : ℝ) (he : eps0.mem ε) (hm : eMass.mem m) :
    (80.61 : ℝ) ≤ kSq ε m ∧ kSq ε m ≤ (80.63 : ℝ) := by
  obtain ⟨e1, e2⟩ := he
  obtain ⟨m1, m2⟩ := hm
  have e1' : (8.8541878128e-12 - 0.0000000013e-12 : ℝ) ≤ ε := e1
  have e2' : ε ≤ (8.8541878128e-12 + 0.0000000013e-12 : ℝ) := e2
  have m1' : (9.1093837015e-31 - 0.0000000028e-31 : ℝ) ≤ m := m1
  have m2' : m ≤ (9.1093837015e-31 + 0.0000000028e-31 : ℝ) := m2
  have hp1 := Real.pi_gt_d4
  have hp2 := Real.pi_lt_d4
  have pp1 : (3.1415 : ℝ) ^ 2 ≤ Real.pi ^ 2 := pow_le_pow_left₀ (by norm_num) hp1.le 2
  have pp2 : Real.pi ^ 2 ≤ (3.1416 : ℝ) ^ 2 := pow_le_pow_left₀ Real.pi_pos.le hp2.le 2
  have em1 : (8.8541878128e-12 - 0.0000000013e-12 : ℝ) * (9.1093837015e-31 - 0.0000000028e-31) ≤ ε * m :=
    mul_le_mul e1' m1' (by norm_num) (by linarith)
  have em2 : ε * m ≤ (8.8541878128e-12 + 0.0000000013e-12 : ℝ) * (9.1093837015e-31 + 0.0000000028e-31) :=
    mul_le_mul e2' m2' (by linarith) (by norm_num)
  have X1 : (3.1415 : ℝ) ^ 2 * ((8.8541878128e-12 - 0.0000000013e-12) * (9.1093837015e-31 - 0.0000000028e-31))
      ≤ Real.pi ^ 2 * (ε * m) := mul_le_mul pp1 em1 (by norm_num) (by positivity)
  have hem : (0 : ℝ) ≤ ε * m := le_trans (by norm_num) em1
  have X2 : Real.pi ^ 2 * (ε * m) ≤
      (3.1416 : ℝ) ^ 2 * ((8.8541878128e-12 + 0.0000000013e-12) * (9.1093837015e-31 + 0.0000000028e-31)) :=
    mul_le_mul pp2 em2 hem (by norm_num)
  have hpos : (0 : ℝ) < 4 * Real.pi ^ 2 * ε * m := by
    have : (0 : ℝ) < Real.pi ^ 2 * (ε * m) := lt_of_lt_of_le (by norm_num) X1
    nlinarith
  have hre : 4 * Real.pi ^ 2 * ε * m = 4 * (Real.pi ^ 2 * (ε * m)) := by ring
  unfold kSq
  constructor
  · rw [le_div_iff₀ hpos, hre]; nlinarith
  · rw [div_le_iff₀ hpos, hre]; nlinarith

theorem handbook_within (ε m : ℝ) (he : eps0.mem ε) (hm : eMass.mem m) :
    (80.61 : ℝ) ≤ 8.979 ^ 2 ∧ (8.979 : ℝ) ^ 2 ≤ 80.63 := by
  constructor <;> norm_num

theorem f2_density : (1.24e12 : ℝ) < (10e6) ^ 2 / 80.63 ∧ (10e6 : ℝ) ^ 2 / 80.61 < 1.241e12 := by
  constructor <;> norm_num

theorem corona_ring : (1.22 : ℝ) * 550e-9 / 20e-6 = 0.03355 := by norm_num

theorem maekawa_fresnel : (1.456 : ℝ) < 2 * 0.5 / (343.2 / 500) ∧ 2 * 0.5 / (343.2 / 500) < (1.457 : ℝ) := by
  constructor <;> norm_num

end WikiPhysics.AtmosphericDiffraction
