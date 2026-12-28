import WikiPhysics.Basic

/-!
# Bulk modulus — מודול הנפח

* `gas_isothermal`, `gas_adiabatic`: from d(pV) = 0 and d(pV^γ) = 0 one gets K = p and K = γp.
* `from_young`: three compressions p/E and six expansions νp/E give K = E/(3(1 − 2ν)); `steel`.
* `born_modulus`: equilibrium of −A/r + B/r^m gives U'' = (m − 1)A/r³ and K = (m − 1)A/(18 r⁴). `salt_energy`.
* `electron_gas`: K = (5/3)·(2/5) n E_F = (2/3) n E_F; `potassium`: 3.18 GPa.
* `bubbles`: 1 % of air gives K = 1.41·10⁷ Pa and a sound speed between 119 and 120 m/s. `mariana`, `copper`, `newton_laplace`.
* `lower_mantle`, `stored_energy`, `nuclear_matter`.
* `murnaghan_diamond`: 0.8513⁴ (1 + 400/443) ≈ 1.

**Experimental axioms:** the speed of sound in water at 20 °C, 1482.66 m/s to 1 part in 30 000 (Greenspan & Tschiegg 1957, published bar);
the bulk modulus of potassium, 3.1 GPa, with our bar ± 0.1.
* `water_modulus`: 2.194 < K_S < 2.195 GPa. `water_compressibility`: 4.58 < κ_T < 4.60 (10⁻¹⁰/Pa).
* `potassium_within_error_bar`.

**From memory:** density, expansion coefficient and heat capacity of water, the sound speeds of copper, the lattice energy of salt.
-/

namespace WikiPhysics.BulkModulusBasics

noncomputable section

axiom cWater : ℝ
axiom cWater_bar : (pm 1482.66 0.05).mem cWater
/-- GPa -/
axiom Kpot : ℝ
axiom Kpot_bar : (pm 3.1 0.1).mem Kpot

theorem gas_isothermal (p V dp dV : ℝ) (hV : dV ≠ 0) (h : V * dp + p * dV = 0) : -V * (dp / dV) = p := by
  field_simp; linarith

/-- after division of d(pV^γ) = 0 by V^(γ−1) -/
theorem gas_adiabatic (p V g dp dV : ℝ) (hV : dV ≠ 0) (h : V * dp + g * p * dV = 0) : -V * (dp / dV) = g * p := by
  field_simp; linarith

theorem from_young (p E nu eps : ℝ) (hp : p ≠ 0) (hE : E ≠ 0) (hn : 1 - 2 * nu ≠ 0) (h : eps = p / E - 2 * (nu * p / E)) :
    p / (3 * eps) = E / (3 * (1 - 2 * nu)) := by
  have h1 : eps = p * (1 - 2 * nu) / E := by rw [h]; ring
  rw [h1]
  field_simp

theorem steel : (158 : ℝ) < 200 / (3 * (1 - 2 * 0.29)) ∧ (200 : ℝ) / (3 * (1 - 2 * 0.29)) < 159 := by constructor <;> norm_num

/-- b stands for B/r^m at r = r₀; U' = 0 is A/r² = m b/r and U'' = −2A/r³ + m(m+1) b/r² -/
theorem born_modulus (A b m r : ℝ) (hr : r ≠ 0) (h : A / r ^ 2 = m * b / r) :
    2 * r ^ 3 * ((-2 * A / r ^ 3 + m * (m + 1) * b / r ^ 2) / (36 * r ^ 4)) = (m - 1) * A / (18 * r ^ 4) := by
  have h1 : A = m * b * r := by
    field_simp at h
    linarith
  rw [h1]
  field_simp
  ring

/-- eV: 8.924·(1 − 1/7.9) -/
theorem salt_energy : (7.79 : ℝ) < 8.924 * (1 - 1 / 7.9) ∧ (8.924 : ℝ) * (1 - 1 / 7.9) < 7.80 ∧ |(8.924 : ℝ) * (1 - 1 / 7.9) / 8.16 - 1| < 0.05 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [abs_lt]; constructor <;> norm_num

/-- m from K = 24.42 GPa: k_e e² = 2.30708e-28 J m -/
theorem salt_exponent : (7.88 : ℝ) < 24.42e9 * 18 * (2.82e-10) ^ 4 / (1.7476 * 2.30708e-28) + 1 ∧
    (24.42e9 : ℝ) * 18 * (2.82e-10) ^ 4 / (1.7476 * 2.30708e-28) + 1 < 7.91 := by constructor <;> norm_num

theorem electron_gas (n E : ℝ) : 5 / 3 * (2 / 5 * n * E) = 2 / 3 * n * E := by ring

def potassiumTheory : ℝ := 2 / 3 * 1.4035e28 * (2.1216 * 1.602176634e-19) / 1e9

theorem potassium : (3.17 : ℝ) < potassiumTheory ∧ potassiumTheory < 3.19 := by unfold potassiumTheory; constructor <;> norm_num

theorem potassium_within_error_bar : (pm 3.1 0.1).mem potassiumTheory := by
  obtain ⟨a, b⟩ := potassium
  dsimp only [Bar.mem, pm]; constructor <;> linarith

theorem mariana : (0.050 : ℝ) < 1030 * 9.81 * 10935 / 2.2e9 ∧ (1030 : ℝ) * 9.81 * 10935 / 2.2e9 < 0.051 := by constructor <;> norm_num

theorem copper : (1.37e11 : ℝ) < 8940 * (4760 ^ 2 - 4 / 3 * 2325 ^ 2) ∧ (8940 : ℝ) * (4760 ^ 2 - 4 / 3 * 2325 ^ 2) < 1.39e11 := by constructor <;> norm_num

theorem newton_laplace : (290 : ℝ) ^ 2 < 101325 / 1.204 ∧ (101325 / 1.204 : ℝ) < 291 ^ 2 ∧ (343 : ℝ) ^ 2 < 1.4 * 101325 / 1.204 ∧ (1.4 * 101325 / 1.204 : ℝ) < 344 ^ 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

def Kbubbles : ℝ := 1 / (0.01 / 1.41855e5 + 0.99 / 2.19e9)

theorem bubbles : (1.40e7 : ℝ) < Kbubbles ∧ Kbubbles < 1.42e7 ∧ (119 : ℝ) ^ 2 < Kbubbles / 988.2 ∧ Kbubbles / 988.2 < 120 ^ 2 := by
  unfold Kbubbles; refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

theorem water_modulus : (2.194e9 : ℝ) < 998.21 * cWater ^ 2 ∧ 998.21 * cWater ^ 2 < 2.195e9 := by
  obtain ⟨a, b⟩ := cWater_bar
  dsimp only [pm] at a b
  constructor <;> nlinarith

/-- κ_T = κ_S + T α²/(ρ c_p) at the central value -/
theorem water_compressibility : (4.58e-10 : ℝ) < 1 / (998.21 * 1482.66 ^ 2) + 293.15 * (2.068e-4) ^ 2 / (998.21 * 4184) ∧
    1 / (998.21 * 1482.66 ^ 2) + 293.15 * (2.068e-4) ^ 2 / (998.21 * 4184) < (4.60e-10 : ℝ) := by constructor <;> norm_num

theorem lower_mantle : (6.4e11 : ℝ) < 5570 * (13700 ^ 2 - 4 / 3 * 7260 ^ 2) ∧ (5570 : ℝ) * (13700 ^ 2 - 4 / 3 * 7260 ^ 2) < 6.6e11 := by constructor <;> norm_num

theorem stored_energy : (2270 : ℝ) < (1e8) ^ 2 * 1e-3 / (2 * 2.2e9) ∧ ((1e8 : ℝ)) ^ 2 * 1e-3 / (2 * 2.2e9) < 2280 := by constructor <;> norm_num

theorem nuclear_matter : (6.8e32 : ℝ) < 1.6e44 * (240 * 1.602176634e-13) / 9 ∧ (1.6e44 : ℝ) * (240 * 1.602176634e-13) / 9 < 6.9e32 := by constructor <;> norm_num

theorem murnaghan_diamond : (1 : ℝ) < 0.8515 ^ 4 * (1 + 4 * 100 / 443) ∧ (0.8510 : ℝ) ^ 4 * (1 + 4 * 100 / 443) < 1 := by constructor <;> norm_num

end

end WikiPhysics.BulkModulusBasics
