import WikiPhysics.Basic

/-!
# Hund's rules — כללי הונד

Checks of the counting, the spin–orbit algebra and the worked numbers in the article.

* `microstates_p2`: C(6,2) = 15 = 5 (¹D) + 9 (³P) + 1 (¹S);
* `microstates_d2`: C(10,2) = 45 = 1 + 5 + 9 + 9 + 21 (¹S, ¹D, ¹G, ³P, ³F);
* `LdotS`: from J² = L² + 2L·S + S², `L·S = (J(J+1) − L(L+1) − S(S+1))/2`;
* `lande_interval`: `E_J − E_{J−1} = ζJ` for `E_J = (ζ/2)(J(J+1) − L(L+1) − S(S+1))`;
* `triplet_P_levels`: for L = S = 1 the levels are −2ζ, −ζ, +ζ;
* `gJ_Dy`, `gJ_Ho`, `gJ_Gd`: Landé factors 4/3, 5/4, 2; `mu_Dy`, `mu_Ho`, `mu_Gd`: the effective moments
  g_J√(J(J+1)) lie in (10.64, 10.65), (10.60, 10.61), (7.93, 7.94) (checked on squares);
* `Fe2_term`: for 3d⁶, S = 2 and L = 2; `Dy_term`: for 4f⁹, S = 5/2 and L = 5.

**Experimental axioms (values quoted from memory, bars are ours: ±0.05 cm⁻¹).** The fine-structure levels of
atomic oxygen, ³P₁ at 158.265 cm⁻¹ and ³P₀ at 226.977 cm⁻¹ above ³P₂.
* `oxygen_inverted`: the measured levels are ordered ³P₂ < ³P₁ < ³P₀ (an inverted multiplet, as the third rule
  predicts for a more than half-filled shell);
* `oxygen_lande_excluded`: the measured interval ratio (E₁ − E₂)/(E₀ − E₁) lies in (2.29, 2.32), so the exact
  Landé ratio 2 is outside the bar: LS coupling is only approximate.
-/

namespace WikiPhysics.HundsRules

noncomputable section

theorem microstates_p2 : Nat.choose 6 2 = 15 ∧ 5 + 9 + 1 = 15 := by
  constructor <;> decide

theorem microstates_d2 : Nat.choose 10 2 = 45 ∧ 1 + 5 + 9 + 9 + 21 = 45 := by
  constructor <;> decide

theorem LdotS (LS J2 L2 S2 : ℝ) (h : J2 = L2 + 2 * LS + S2) : LS = (J2 - L2 - S2) / 2 := by
  linarith

/-- Energy of level J in a term (L, S) with spin–orbit constant ζ. -/
def EJ (ζ L S J : ℝ) : ℝ := ζ / 2 * (J * (J + 1) - L * (L + 1) - S * (S + 1))

theorem lande_interval (ζ L S J : ℝ) : EJ ζ L S J - EJ ζ L S (J - 1) = ζ * J := by
  unfold EJ; ring

theorem triplet_P_levels (ζ : ℝ) :
    EJ ζ 1 1 0 = -2 * ζ ∧ EJ ζ 1 1 1 = -ζ ∧ EJ ζ 1 1 2 = ζ := by
  unfold EJ; refine ⟨?_, ?_, ?_⟩ <;> ring

/-- Landé g factor. -/
def gJ (L S J : ℝ) : ℝ := 1 + (J * (J + 1) + S * (S + 1) - L * (L + 1)) / (2 * J * (J + 1))

theorem gJ_Dy : gJ 5 (5 / 2) (15 / 2) = 4 / 3 := by unfold gJ; norm_num
theorem gJ_Ho : gJ 6 2 8 = 5 / 4 := by unfold gJ; norm_num
theorem gJ_Gd : gJ 0 (7 / 2) (7 / 2) = 2 := by unfold gJ; norm_num

/-- μ_eff² = g²J(J+1); bounds checked on squares. -/
theorem mu_Dy : (10.64 : ℝ) ^ 2 < (4 / 3) ^ 2 * ((15 / 2) * (17 / 2)) ∧
    (4 / 3 : ℝ) ^ 2 * ((15 / 2) * (17 / 2)) < (10.65 : ℝ) ^ 2 := by
  constructor <;> norm_num

theorem mu_Ho : (10.60 : ℝ) ^ 2 < (5 / 4) ^ 2 * (8 * 9) ∧ (5 / 4 : ℝ) ^ 2 * (8 * 9) < (10.61 : ℝ) ^ 2 := by
  constructor <;> norm_num

theorem mu_Gd : (7.93 : ℝ) ^ 2 < 2 ^ 2 * ((7 / 2) * (9 / 2)) ∧ (2 : ℝ) ^ 2 * ((7 / 2) * (9 / 2)) < (7.94 : ℝ) ^ 2 := by
  constructor <;> norm_num

theorem sqrt_6375 : (7.98 : ℝ) ^ 2 < 63.75 ∧ (63.75 : ℝ) < 7.99 ^ 2 := by
  constructor <;> norm_num

/-- 3d⁶: five spin-up electrons (m = 2..−2) and one spin-down in m = 2. -/
theorem Fe2_term : (5 : ℝ) * (1 / 2) - 1 / 2 = 2 ∧ ((2 : ℤ) + 1 + 0 - 1 - 2) + 2 = 2 := by
  constructor <;> norm_num

/-- 4f⁹: seven spin-up, two spin-down in m = 3, 2. -/
theorem Dy_term : (7 : ℝ) * (1 / 2) - 2 * (1 / 2) = 5 / 2 ∧ ((3 : ℤ) + 2 + 1 + 0 - 1 - 2 - 3) + 3 + 2 = 5 := by
  constructor <;> norm_num

/-! ## Oxygen fine structure (measured) -/

/-- ³P₁ level of O I above ³P₂, cm⁻¹. -/
axiom E1_O : ℝ
/-- ³P₀ level of O I above ³P₂, cm⁻¹. -/
axiom E0_O : ℝ
/-- 158.265 ± 0.05 cm⁻¹ (value from memory, bar ours). -/
axiom E1_O_bar : (pm 158.265 0.05).mem E1_O
/-- 226.977 ± 0.05 cm⁻¹ (value from memory, bar ours). -/
axiom E0_O_bar : (pm 226.977 0.05).mem E0_O

theorem oxygen_inverted : 0 < E1_O ∧ E1_O < E0_O := by
  have a1 : (158.265 : ℝ) - 0.05 ≤ E1_O := E1_O_bar.1
  have a2 : E1_O ≤ (158.265 : ℝ) + 0.05 := E1_O_bar.2
  have b1 : (226.977 : ℝ) - 0.05 ≤ E0_O := E0_O_bar.1
  constructor <;> linarith

theorem oxygen_lande_excluded :
    2.29 < E1_O / (E0_O - E1_O) ∧ E1_O / (E0_O - E1_O) < 2.32 := by
  have a1 : (158.265 : ℝ) - 0.05 ≤ E1_O := E1_O_bar.1
  have a2 : E1_O ≤ (158.265 : ℝ) + 0.05 := E1_O_bar.2
  have b1 : (226.977 : ℝ) - 0.05 ≤ E0_O := E0_O_bar.1
  have b2 : E0_O ≤ (226.977 : ℝ) + 0.05 := E0_O_bar.2
  have hd : 0 < E0_O - E1_O := by linarith
  constructor
  · rw [lt_div_iff₀ hd]; linarith
  · rw [div_lt_iff₀ hd]; linarith

end

end WikiPhysics.HundsRules
