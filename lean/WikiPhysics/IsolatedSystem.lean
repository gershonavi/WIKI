import WikiPhysics.Basic

/-!
# Isolated system (מערכת מבודדת)

Checks of the worked examples of the article.

* **Joule free expansion** of one mole of ideal gas into twice the volume: `ΔS = R ln 2`
  lies between 5.76 and 5.77 J/K (`R = k_B N_A` exact).
* **Two equal bodies** with heat capacity `C` at `T₁ ≠ T₂` brought into contact inside an
  isolated box: the final temperature is the mean, and the entropy change
  `C ln(T_f²/(T₁T₂))` is strictly positive (proved symbolically: `((T₁+T₂)/2)² > T₁T₂`).
  The numbers `T₁ = 373.15 K`, `T₂ = 273.15 K` give `T_f = 323.15 K`.
* **Two Einstein solids** of 3 oscillators sharing 6 quanta: the multiplicities
  `Ω(3, q) = C(q + 2, 2)` give the products 28, 63, 90, 100, 90, 63, 28, whose sum is
  `462 = C(11, 6)`.
* **Annihilation at rest**: the invariant mass `2 × 0.511 MeV = 1.022 MeV` of the isolated
  system is carried by two photons of 0.511 MeV with opposite momenta.

No experimental axiom: every example is an exact consequence of conservation laws and of the
ideal-gas and Einstein-solid models; the article quotes no measurement to compare with.
-/

namespace WikiPhysics.IsolatedSystem

open WikiPhysics Real

theorem joule_expansion : 5.76 < R * Real.log 2 ∧ R * Real.log 2 < 5.77 := by
  have l1 := Real.log_two_gt_d9; have l2 := Real.log_two_lt_d9
  unfold R kB NA
  constructor <;> nlinarith

/-- Entropy is produced when two equal bodies equilibrate. -/
theorem mixing_entropy_pos (C T₁ T₂ : ℝ) (hC : 0 < C) (h1 : 0 < T₁) (h2 : 0 < T₂) (hne : T₁ ≠ T₂) :
    0 < C * Real.log (((T₁ + T₂) / 2) ^ 2 / (T₁ * T₂)) := by
  apply mul_pos hC
  apply Real.log_pos
  have hp : 0 < T₁ * T₂ := mul_pos h1 h2
  rw [one_lt_div hp]
  have : 0 < (T₁ - T₂) ^ 2 := by
    have : T₁ - T₂ ≠ 0 := sub_ne_zero.mpr hne
    positivity
  nlinarith

theorem final_temperature : ((373.15 : ℝ) + 273.15) / 2 = 323.15 := by norm_num

/-- Multiplicity of an Einstein solid with 3 oscillators. -/
def omega3 (q : ℕ) : ℕ := Nat.choose (q + 2) 2

theorem einstein_products :
    (List.range 7).map (fun q => omega3 q * omega3 (6 - q)) = [28, 63, 90, 100, 90, 63, 28] := by
  decide

theorem einstein_total :
    ((List.range 7).map (fun q => omega3 q * omega3 (6 - q))).sum = 462 ∧ Nat.choose 11 6 = 462 := by
  decide

theorem annihilation : (2 : ℝ) * 0.511 = 1.022 ∧ (0.511 : ℝ) + 0.511 = 1.022 ∧ (0.511 : ℝ) - 0.511 = 0 := by
  norm_num

end WikiPhysics.IsolatedSystem
