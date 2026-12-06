import WikiPhysics.Basic

/-!
# Polymer science (מדע הפולימרים)

* **Molecular-weight averages.** A 50:50 (by number) mixture of chains of 10 000 and 100 000 g/mol:
  Mₙ = 55 000, M_w = (10⁸ + 10¹⁰)/(110 000) = 91 818.18…, PDI = M_w/Mₙ between 1.66 and 1.67.
* **Carothers.** In step-growth polymerization with extent of reaction p, Xₙ = 1/(1 − p):
  p = 0.99 → 100, p = 0.995 → 200. With a stoichiometric ratio r, Xₙ = (1 + r)/(1 + r − 2rp);
  at p = 1 this is (1 + r)/(1 − r): r = 0.99 gives 199.
* **Flory–Schulz.** For the most probable distribution, Mw/Mn = 1 + p (from the sums
  Σ x pˣ⁻¹ = 1/(1−p)², Σ x² pˣ⁻¹ = (1+p)/(1−p)³; proved as an algebraic identity).
* **Flory–Fox** for polystyrene, T_g = 373 − 10⁵/Mₙ (K): at Mₙ = 10 000, 363 K.
* **Crosslinked rubber**: G = ρRT/M_c with ρ = 920 kg/m³, M_c = 5 kg/mol, T = 298 K: between 0.45 and 0.46 MPa.
-/

namespace WikiPhysics.PolymerScience

theorem mixture_averages : (10000 + 100000) / 2 = (55000 : ℝ) ∧
    (1.66 : ℝ) < ((10000 : ℝ) ^ 2 + 100000 ^ 2) / (10000 + 100000) / 55000 ∧
    ((10000 : ℝ) ^ 2 + 100000 ^ 2) / (10000 + 100000) / 55000 < 1.67 := by norm_num

theorem carothers : 1 / (1 - (0.99 : ℝ)) = 100 ∧ 1 / (1 - (0.995 : ℝ)) = 200 := by norm_num

theorem carothers_stoich_complete (r : ℝ) : (1 + r) / (1 + r - 2 * r * 1) = (1 + r) / (1 - r) := by ring_nf

theorem carothers_r099 : (1 + (0.99 : ℝ)) / (1 - 0.99) = 199 := by norm_num

/-- Mw/Mn = [(1+p)/(1−p)³] / [1/(1−p)²] = (1 + p)/(1 − p) ⋅ … : the ratio of the two sums divided by
    Xₙ = 1/(1−p) gives 1 + p. -/
theorem flory_schulz_pdi (p : ℝ) (hp : p ≠ 1) :
    ((1 + p) / (1 - p) ^ 3 / (1 / (1 - p) ^ 2)) / (1 / (1 - p)) = 1 + p := by
  have h : (1 - p) ≠ 0 := sub_ne_zero.mpr (Ne.symm hp)
  first | (field_simp; ring) | field_simp

theorem flory_fox_ps : (373 : ℝ) - 1e5 / 10000 = 363 := by norm_num

theorem rubber_modulus : (0.45e6 : ℝ) < 920 * 8.314 * 298 / 5 ∧ (920 : ℝ) * 8.314 * 298 / 5 < 0.46e6 := by norm_num

end WikiPhysics.PolymerScience
