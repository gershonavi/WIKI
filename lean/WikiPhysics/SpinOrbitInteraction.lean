import WikiPhysics.Basic

/-!
# Spin–orbit interaction — worked numbers

* ⟨L·S⟩/ħ² = [j(j+1) − ℓ(ℓ+1) − s(s+1)]/2 for p and d electrons; Landé interval rule (ℓ + ½);
* hydrogen n = 2: β = 2(μ₀/4π)μ_B² / (n³a₀³ ℓ(ℓ+½)(ℓ+1)) with n = 2, ℓ = 1,
  splitting 3β/2 ≈ 10.95 GHz, identical to α⁴m_ec²/32;
* ALPHA (2020): antihydrogen 2P fine structure 10.88 ± 0.19 GHz — the Thomas-halved spin–orbit
  value lies inside; without the Thomas half (×2) it is excluded;
* the effective field seen by the 2p electron, β/μ_B ≈ 0.52 T;
* sodium D doublet: c/588.995 nm − c/589.592 nm ≈ 516 GHz;
* rare-earth multiplet gap 130 meV ≈ 1509 K.
-/

namespace WikiPhysics.SpinOrbitInteraction

/-- ⟨L·S⟩/ħ² for given j, ℓ and s = 1/2. -/
noncomputable def LS (j l : ℝ) : ℝ := (j * (j + 1) - l * (l + 1) - 1 / 2 * (1 / 2 + 1)) / 2

theorem LS_p : LS (3 / 2) 1 = 1 / 2 ∧ LS (1 / 2) 1 = -1 := by
  unfold LS; constructor <;> norm_num

theorem LS_d : LS (5 / 2) 2 = 1 ∧ LS (3 / 2) 2 = -3 / 2 := by
  unfold LS; constructor <;> norm_num

/-- Landé interval rule: LS(ℓ+½, ℓ) − LS(ℓ−½, ℓ) = ℓ + ½ for every ℓ. -/
theorem lande_interval (l : ℝ) : LS (l + 1 / 2) l - LS (l - 1 / 2) l = l + 1 / 2 := by
  unfold LS; ring

/-- Bohr magneton (CODATA 2018) and Bohr radius (m). -/
def muB : ℝ := 9.2740100783e-24
def a0 : ℝ := 5.29177210903e-11

/-- β(n = 2, ℓ = 1) in joules, with μ₀/4π = 10⁻⁷. -/
noncomputable def beta21 : ℝ := 2 * 1e-7 * muB ^ 2 / (8 * a0 ^ 3 * (1 * (3 / 2) * 2))

/-- Fine-structure splitting 3β/2h in GHz. -/
noncomputable def splitGHz : ℝ := 3 / 2 * beta21 / h / 1e9

theorem split_value : (10.94 : ℝ) < splitGHz ∧ splitGHz < 10.96 := by
  unfold splitGHz beta21 muB a0 h; constructor <;> norm_num

/-- ALPHA collaboration (Nature 578, 375, 2020): antihydrogen 2P₁/₂–2P₃/₂ = 10.88 ± 0.19 GHz. -/
axiom fsAntiH : ℝ
axiom fsAntiH_measured : (pm 10.88 0.19).mem fsAntiH

theorem thomas_within_error_bar : (pm 10.88 0.19).mem splitGHz := by
  obtain ⟨h1, h2⟩ := split_value
  constructor
  · change (10.88 : ℝ) - 0.19 ≤ _; linarith
  · change _ ≤ (10.88 : ℝ) + 0.19; linarith

/-- Without the Thomas half the splitting would be doubled (> 21.8 GHz): excluded. -/
theorem no_thomas_excluded : ¬ (pm 10.88 0.19).mem (2 * splitGHz) := by
  obtain ⟨h1, _⟩ := split_value
  rintro ⟨_, h4⟩
  change _ ≤ (10.88 : ℝ) + 0.19 at h4
  linarith

/-- Effective field on the 2p electron: β/μ_B ∈ (0.52, 0.53) T. -/
theorem effective_field : (0.52 : ℝ) < beta21 / muB ∧ beta21 / muB < 0.53 := by
  unfold beta21 muB a0; constructor <;> norm_num

/-- Sodium D doublet: c/588.995 nm − c/589.592 nm ∈ (515, 516) GHz. -/
theorem sodium_doublet : (515e9 : ℝ) < c / 588.995e-9 - c / 589.592e-9 ∧
    c / 588.995e-9 - c / 589.592e-9 < (516e9 : ℝ) := by
  unfold c; constructor <;> norm_num

/-- Rare-earth first excited multiplet: 0.130 eV / k_B ∈ (1508, 1509) K. -/
theorem rare_earth_gap : (1508 : ℝ) < 0.130 * e / kB ∧ 0.130 * e / kB < 1509 := by
  unfold e kB; constructor <;> norm_num

end WikiPhysics.SpinOrbitInteraction
