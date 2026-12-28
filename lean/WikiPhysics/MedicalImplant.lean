import WikiPhysics.Basic

/-!
# Medical implant (שתל (רפואה))

Exact statements:
* `load_share`: equal strain in two parallel parts divides the force in proportion to `E A`;
* `shares`, `bending`: the numbers of the femoral stem (bone 18 GPa, titanium 110, steel 210; geometry chosen for the example);
* `foam`: `E = E_s (1-φ)²` at 40 % pores, and the porosity that reaches 18 GPa;
* `wear`, `pacemaker`: orders of magnitude of the debris and battery examples.

Experiment (axioms): survival of hip replacements in national registries, Evans et al., Lancet 2019, with the published 95 % confidence
intervals read as bars: `S15` in [0.892, 0.896], `S25` in [0.571, 0.587].
`constant_rate_outside_error_bar`: a constant failure rate would give `S25³ = S15⁵`; the measured values exclude it.
The two numbers come from different groups of patients, so this is a statement about the reported curve and not about one device.

Not checked: the biological response of bone, fatigue. The moduli are quoted in the English article; wear rate, debris size, joint force
and battery figures are typical values from memory.
-/

namespace WikiPhysics.MedicalImplant

noncomputable section

theorem load_share (Eb Ab Es As ε : ℝ) (hε : ε ≠ 0) :
    Eb * Ab * ε / (Eb * Ab * ε + Es * As * ε) = Eb * Ab / (Eb * Ab + Es * As) := by
  rw [← add_mul, mul_div_mul_right _ _ hε]

/-- areas in units of π/4 mm²: bone 30² - 14², stem 14² -/
theorem shares :
    (0.782 : ℝ) < 18 * (30 ^ 2 - 14 ^ 2) / (18 * (30 ^ 2 - 14 ^ 2) + 18 * 14 ^ 2) ∧
    (18 : ℝ) * (30 ^ 2 - 14 ^ 2) / (18 * (30 ^ 2 - 14 ^ 2) + 18 * 14 ^ 2) < 0.783 ∧
    (0.37 : ℝ) < 18 * (30 ^ 2 - 14 ^ 2) / (18 * (30 ^ 2 - 14 ^ 2) + 110 * 14 ^ 2) ∧
    (18 : ℝ) * (30 ^ 2 - 14 ^ 2) / (18 * (30 ^ 2 - 14 ^ 2) + 110 * 14 ^ 2) < 0.371 ∧
    (0.235 : ℝ) < 18 * (30 ^ 2 - 14 ^ 2) / (18 * (30 ^ 2 - 14 ^ 2) + 210 * 14 ^ 2) ∧
    (18 : ℝ) * (30 ^ 2 - 14 ^ 2) / (18 * (30 ^ 2 - 14 ^ 2) + 210 * 14 ^ 2) < 0.236 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- second moments in units of π/64 mm⁴ -/
theorem bending :
    (0.76 : ℝ) < 18 * (30 ^ 4 - 14 ^ 4) / (18 * (30 ^ 4 - 14 ^ 4) + 110 * 14 ^ 4) ∧
    (18 : ℝ) * (30 ^ 4 - 14 ^ 4) / (18 * (30 ^ 4 - 14 ^ 4) + 110 * 14 ^ 4) < 0.77 := by
  constructor <;> norm_num

theorem foam : (110 : ℝ) * (1 - 0.4) ^ 2 = 39.6 ∧ (110 : ℝ) * (1 - 0.6) ^ 2 < 18 ∧ (18 : ℝ) < 110 * (1 - 0.59) ^ 2 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

theorem wear : (61 : ℝ) < 3.1415 * 14 ^ 2 * 0.1 ∧ (3.1416 : ℝ) * 14 ^ 2 * 0.1 < 62 ∧
    (9e11 : ℝ) < 61.5e9 / 0.0655 ∧ (61.6e9 : ℝ) / 0.0654 < 1e12 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem pacemaker : (11.4 : ℝ) < 1 / 1e-5 / 8766 ∧ (1 : ℝ) / 1e-5 / 8766 < 11.5 := by constructor <;> norm_num

/-! ## Survival of hip replacements -/

axiom S15 : ℝ
axiom S15_bar : (0.892 : ℝ) ≤ S15 ∧ S15 ≤ 0.896
axiom S25 : ℝ
axiom S25_bar : (0.571 : ℝ) ≤ S25 ∧ S25 ≤ 0.587

theorem constant_rate_outside_error_bar : 2 * S25 ^ 3 < S15 ^ 5 := by
  have a : S25 ^ 3 ≤ 0.587 ^ 3 := by
    have h0 : (0 : ℝ) ≤ S25 := by linarith [S25_bar.1]
    have := S25_bar.2
    gcongr
  have b : (0.892 : ℝ) ^ 5 ≤ S15 ^ 5 := by
    have := S15_bar.1
    gcongr
  have c : (2 : ℝ) * 0.587 ^ 3 < 0.892 ^ 5 := by norm_num
  linarith

/-- the constant-rate extrapolation 0.83: 0.83³ = 0.572 is close to 0.894⁵ = 0.571 -/
theorem extrapolation : (0.829 : ℝ) ^ 3 < 0.894 ^ 5 ∧ (0.894 : ℝ) ^ 5 < 0.830 ^ 3 := by constructor <;> norm_num

end

end WikiPhysics.MedicalImplant
