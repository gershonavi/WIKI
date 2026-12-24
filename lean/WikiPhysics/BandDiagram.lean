import WikiPhysics.Basic

/-!
# Band diagram — the abrupt p–n junction and the Schottky–Mott rule

Part 1 (worked numbers, no experiment). Silicon abrupt junction, N_A = N_D = 10¹⁶ cm⁻³,
built-in potential V_bi = 0.714 V (from (k_BT/q) ln(N_A N_D/n_i²) with n_i = 10¹⁰ cm⁻³; the
logarithm itself is not evaluated here). Depletion approximation:
W = √(2ε V_bi (1/N_A + 1/N_D)/q), peak field E_max = 2V_bi/W.
* `depletion_width`: 0.42 μm < W < 0.44 μm;
* `peak_field`: E_max between 3.2 and 3.4 MV/m for W in that range.

Part 2 (experiment). Schottky barrier of gold on n-type silicon, φ_B ≈ 0.80 eV (standard
textbook value); reported values scatter by a few hundredths of an eV, so the bar ± 0.05 eV is
*ours*.
* `schottky_mott_excluded`: the Schottky–Mott rule φ_B = φ_m − χ with φ_m(Au) = 5.1 eV and
  χ(Si) = 4.05 eV gives 1.05 eV, excluded (Fermi-level pinning). No model in this file predicts
  0.80 eV: this is an exclusion only.
-/

namespace WikiPhysics.BandDiagram

def eps : ℝ := 11.7 * 8.8541878128e-12
def Vbi : ℝ := 0.714
def NA' : ℝ := 1e22
def ND' : ℝ := 1e22

noncomputable def W : ℝ := Real.sqrt (2 * eps * Vbi * (1 / NA' + 1 / ND') / e)

theorem depletion_width : (0.42e-6 : ℝ) < W ∧ W < 0.44e-6 := by
  unfold W eps Vbi NA' ND' e
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem peak_field (w : ℝ) (h1 : 0.42e-6 < w) (h2 : w < 0.44e-6) :
    3.2e6 < 2 * Vbi / w ∧ 2 * Vbi / w < 3.4e6 := by
  unfold Vbi
  constructor
  · rw [lt_div_iff₀ (by linarith)]; nlinarith
  · rw [div_lt_iff₀ (by linarith)]; nlinarith

def barPhiB : Bar := ⟨0.80 - 0.05, 0.80 + 0.05⟩
axiom phiB_Au_nSi : ℝ
axiom phiB_measured : barPhiB.mem phiB_Au_nSi

theorem schottky_mott_excluded : ¬ barPhiB.mem (5.1 - 4.05) := by
  rintro ⟨-, h⟩; norm_num [barPhiB] at h

end WikiPhysics.BandDiagram
