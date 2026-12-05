import WikiPhysics.Basic

/-!
# גילוי הביקוע הגרעיני — the numbers behind the discovery

* Meitner's estimate: the fragments are lighter by about one fifth of a proton mass:
  `938.272/5 ≈ 188 MeV ≈ 200 MeV`.
* Frisch's estimate: two touching fragments with `Z = 46` each, centres `≈ 11.8 fm` apart, repel with
  `k e² Z₁Z₂/d = 1.44 MeV·fm · 46²/11.77 fm ≈ 259 MeV` — the same order.
* Bookkeeping of `²³⁵U + n → ¹⁴¹Ba + ⁹²Kr + 3n`: charge `56 + 36 = 92`, nucleons `141 + 92 + 3 = 236`.
* Barium is about 42 % lighter than uranium: `(238 − 137)/238`.
* Fissility parameter `Z²/A` for uranium-235: `92²/235 ≈ 36.0`, below the critical value ≈ 50.9.
-/

namespace WikiPhysics.FissionDiscovery
open WikiPhysics

theorem fifth_proton : (187 : ℝ) < 938.272 / 5 ∧ (938.272 / 5 : ℝ) < 188 := by
  constructor <;> norm_num

theorem coulomb_fragments : (258 : ℝ) < 1.44 * 46 ^ 2 / 11.77 ∧ (1.44 * 46 ^ 2 / 11.77 : ℝ) < 260 := by
  constructor <;> norm_num

theorem charge_balance : (56 : ℕ) + 36 = 92 := by norm_num
theorem nucleon_balance : (235 : ℕ) + 1 = 141 + 92 + 3 := by norm_num

theorem barium_lighter : (0.42 : ℝ) < (238 - 137) / 238 ∧ ((238 - 137) / 238 : ℝ) < 0.43 := by
  constructor <;> norm_num

theorem fissility_u235 : (36.0 : ℝ) < 92 ^ 2 / 235 ∧ (92 ^ 2 / 235 : ℝ) < 36.1 ∧ (92 ^ 2 / 235 : ℝ) < 50.9 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- Liquid-drop energy of a stretched drop (to second order in the deformation `ε`):
`E_S(1 + 2ε²/5) + E_C(1 − ε²/5)`; the drop is unstable against stretching iff `E_C > 2E_S`. -/
theorem drop_instability (ES EC ε : ℝ) (hε : ε ≠ 0) :
    ES * (1 + 2 * ε ^ 2 / 5) + EC * (1 - ε ^ 2 / 5) < ES + EC ↔ 2 * ES < EC := by
  have hε2 : 0 < ε ^ 2 := by positivity
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

end WikiPhysics.FissionDiscovery
