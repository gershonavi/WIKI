import WikiPhysics.Basic

/-!
# Alpha process — Q value of ¹²C(α,γ)¹⁶O, Gamow peak, Coulomb barriers

* Experimental axiom: atomic mass of ¹⁶O, AME2020: m(¹⁶O) = 15.994 914 619 57(17) u.
  With m(¹²C) = 12 u exactly, m(⁴He) = 4.002 603 254 u and 1 u = 931.494 102 42 MeV,
  the Q value Q = [m(¹²C) + m(⁴He) − m(¹⁶O)]·c² lies in [7.16191, 7.16192] MeV
  for every mass in the bar (propagated bar).
* Within: the tabulated value 7.16 MeV (rounded) agrees.
* Arithmetic: Gamow peak at T₉ = 0.2: E₀ = 0.122 (Z₁²Z₂² μ T₉²)^{1/3} MeV with Z₁²Z₂²μT₉² = 17.28,
  and 2.585³ ≤ 17.28 ≤ 2.586³, so E₀ ≈ 0.315 MeV; the Coulomb barrier 1.44 Z₁Z₂/R grows from
  ≈ 3.7 MeV (C + α) to ≈ 11.7 MeV (Fe-52 + α).
-/

namespace WikiPhysics.AlphaProcess

def ameO16 : Bar := ⟨15.99491461957 - 0.00000000017, 15.99491461957 + 0.00000000017⟩

axiom massO16 : ℝ
axiom massO16_measured : ameO16.mem massO16

theorem q_value (m : ℝ) (hm : ameO16.mem m) :
    (7.16191 : ℝ) ≤ (12 + 4.002603254 - m) * 931.49410242 ∧
    (12 + 4.002603254 - m) * 931.49410242 ≤ (7.16192 : ℝ) := by
  obtain ⟨h1, h2⟩ := hm
  have h1' : (15.99491461957 - 0.00000000017 : ℝ) ≤ m := h1
  have h2' : m ≤ (15.99491461957 + 0.00000000017 : ℝ) := h2
  constructor <;> nlinarith

theorem measured_q_value :
    (7.16191 : ℝ) ≤ (12 + 4.002603254 - massO16) * 931.49410242 ∧
    (12 + 4.002603254 - massO16) * 931.49410242 ≤ (7.16192 : ℝ) :=
  q_value _ massO16_measured

theorem tabulated_rounding : |(7.16 : ℝ) - 7.16192| < 0.005 := by
  rw [abs_lt]; constructor <;> norm_num

theorem gamow_cube : (2.585 : ℝ) ^ 3 ≤ 144 * 3 * 0.2 ^ 2 ∧ (144 * 3 * 0.2 ^ 2 : ℝ) ≤ 2.586 ^ 3 := by
  constructor <;> norm_num

theorem gamow_peak : (0.315 : ℝ) ≤ 0.122 * 2.585 ∧ (0.122 * 2.586 : ℝ) ≤ 0.316 := by
  constructor <;> norm_num

/-- Coulomb barriers with R = 1.2 (A₁^{1/3} + A₂^{1/3}) fm, cube roots given to 4 digits. -/
theorem coulomb_barriers :
    (3.71 : ℝ) ≤ 1.44 * 12 / (1.2 * (2.2894 + 1.5874)) ∧
    (1.44 * 12 / (1.2 * (2.2894 + 1.5874)) : ℝ) ≤ 3.72 ∧
    (11.72 : ℝ) ≤ 1.44 * 52 / (1.2 * (3.7325 + 1.5874)) ∧
    (1.44 * 52 / (1.2 * (3.7325 + 1.5874)) : ℝ) ≤ 11.74 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

end WikiPhysics.AlphaProcess
