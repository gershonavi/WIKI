import WikiPhysics.Basic

/-!
# Magnetic structure (מבנה מגנטי)

* Magnetic space groups: 230 ordinary (colourless) + 230 grey + 1191 black-and-white = 1651.
* MnO: chemical fcc cell a = 4.445 Å; the antiferromagnetic cell is doubled, and the
  magnetic (½ ½ ½) reflection with λ = 1.057 Å has sin θ = λ√3/(4a) ≈ 0.103 (2θ ≈ 11.8°).
* Curie–Weiss: χ = C/(T − θ); for MnO, θ = −610 K and T_N = 118 K give a frustration
  ratio |θ|/T_N > 5.
* Only Fe, Co and Ni have Curie temperatures above 298 K (Gd: 293.4 K).
* Mn²⁺ (S = 5/2): spin-only effective moment g√(S(S+1)) = √35 ≈ 5.92 μ_B.
-/

namespace WikiPhysics.MagneticStructure

theorem shubnikov_count : 230 + 230 + 1191 = 1651 := by norm_num

/-- sin θ for the magnetic (½ ½ ½) peak of MnO. -/
noncomputable def sinTheta : ℝ := 1.057 * √3 / (4 * 4.445)

theorem mno_peak : 0.102 < sinTheta ∧ sinTheta < 0.104 := by
  unfold sinTheta
  have h1 : (1.732 : ℝ) < √3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : √3 < (1.7321 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith

/-- Curie–Weiss susceptibility. -/
noncomputable def chi (C T θ : ℝ) : ℝ := C / (T - θ)

/-- With θ = −T_N (simple two-sublattice mean field), χ(T_N) = C / (2 T_N). -/
theorem chi_at_neel (C TN : ℝ) : chi C TN (-TN) = C / (2 * TN) := by
  unfold chi; ring_nf

theorem mno_frustration : (610 : ℝ) / 118 > 5 := by norm_num

/-- Curie temperatures of the four candidate elements, in tenths of a kelvin. -/
def curie : List (String × ℕ) := [("Fe", 10440), ("Co", 13900), ("Ni", 6300), ("Gd", 2934)]

theorem room_temperature_ferromagnets :
    (curie.filter (fun p => decide (p.2 > 2980))).map Prod.fst = ["Fe", "Co", "Ni"] := by
  decide

/-- Spin-only effective moment of Mn²⁺: 2√(S(S+1)) with S = 5/2 equals √35. -/
theorem mn2_moment : 2 * √((5 / 2 : ℝ) * (5 / 2 + 1)) = √35 := by
  rw [show (5 / 2 : ℝ) * (5 / 2 + 1) = 35 / 4 by norm_num, Real.sqrt_div' _ (by norm_num : (0:ℝ) ≤ 4)]
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  ring

theorem mn2_moment_value : 5.91 < √(35 : ℝ) ∧ √(35 : ℝ) < 5.92 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

end WikiPhysics.MagneticStructure
