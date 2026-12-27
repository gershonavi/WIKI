import WikiPhysics.Basic

/-!
# Principal quantum number — מספר קוונטי ראשי

Checks of the derivations and worked numbers in the article:
* `degeneracy`: `∑_{l=0}^{n-1} (2l+1) = n²` for every n (so 2n² states with spin);
* `shell_capacities`: 2n² = 2, 8, 18, 32 for n = 1..4;
* `mean_radius`: `(3n² - l(l+1))/2` gives 3/2 (1s), 6 (2s), 5 (2p), 27/2 (3s), 21/2 (3d);
* `level_ratio`: `E_n = -E₁/n²` gives E₂/E₁ = 1/4 and `1/4 - 1/9 = 5/36`;
* `rydberg_energy`: `h c R∞ / e ∈ (13.605, 13.606)` eV with R∞ = 10973731.568157 m⁻¹ (CODATA 2022, used as exact);
* `rydberg_atom`: for n = 100, `n² a₀` with a₀ = 52.918 pm is 0.529 µm, and
  `c R∞ (1/99² - 1/100²) ∈ (6.67, 6.69)` GHz;
* `halpha_theory_bounds`: `λ = 36 (1 + m_e/m_p) / (5 R∞)` with m_p/m_e = 1836.15267 lies in (656.46, 656.48) nm.

**Experimental axiom (our bar).** The vacuum wavelength of the hydrogen Hα line (centroid of the
fine-structure components), `λ_Hα ∈ [656.45, 656.48]` nm (around the tabulated 656.28 nm in air,
656.46 nm in vacuum; the bar is ours and covers the fine-structure and Lamb shifts that the Bohr formula omits).
`halpha_within_error_bar`: the Bohr–Rydberg value with the reduced-mass correction lies inside the bar.
-/

namespace WikiPhysics.PrincipalQuantumNumber

open Finset

theorem degeneracy (n : ℕ) : ∑ l ∈ range n, (2 * l + 1) = n ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih => rw [sum_range_succ, ih]; ring

theorem shell_capacities : 2 * 1 ^ 2 = 2 ∧ 2 * 2 ^ 2 = 8 ∧ 2 * 3 ^ 2 = 18 ∧ 2 * 4 ^ 2 = 32 := by norm_num

theorem mean_radius :
    ((3 * 1 ^ 2 - 0 * (0 + 1)) / 2 : ℝ) = 3 / 2 ∧ ((3 * 2 ^ 2 - 0 * (0 + 1)) / 2 : ℝ) = 6 ∧
    ((3 * 2 ^ 2 - 1 * (1 + 1)) / 2 : ℝ) = 5 ∧ ((3 * 3 ^ 2 - 0 * (0 + 1)) / 2 : ℝ) = 27 / 2 ∧
    ((3 * 3 ^ 2 - 2 * (2 + 1)) / 2 : ℝ) = 21 / 2 := by
  norm_num

theorem level_ratio (E1 : ℝ) : (E1 / 2 ^ 2) / E1 = 1 / 4 ∨ E1 = 0 := by
  by_cases h : E1 = 0
  · right; exact h
  · left; first | (field_simp; ring) | field_simp | (field_simp; norm_num)

theorem balmer_alpha : (1 : ℝ) / 2 ^ 2 - 1 / 3 ^ 2 = 5 / 36 := by norm_num

/-- Rydberg constant (CODATA 2022), m⁻¹ -/
def Rinf : ℝ := 10973731.568157

theorem rydberg_energy : (13.605 : ℝ) < h * c * Rinf / e ∧ h * c * Rinf / e < 13.606 := by
  unfold h c Rinf e; norm_num

theorem rydberg_atom : (100 : ℝ) ^ 2 * 52.918e-12 = 0.52918e-6 ∧
    (6.67e9 : ℝ) < c * Rinf * (1 / 99 ^ 2 - 1 / 100 ^ 2) ∧ c * Rinf * (1 / 99 ^ 2 - 1 / 100 ^ 2) < (6.69e9 : ℝ) := by
  unfold c Rinf; norm_num

/-- Hα vacuum wavelength from the Rydberg formula with reduced mass, in nm -/
noncomputable def lamHalpha : ℝ := 36 * (1 + 1 / 1836.15267) / (5 * Rinf) * 1e9

theorem halpha_theory_bounds : (656.46 : ℝ) < lamHalpha ∧ lamHalpha < 656.48 := by
  unfold lamHalpha Rinf; norm_num

axiom lamHalphaExp : ℝ
axiom lamHalphaExp_bar : (656.45 : ℝ) ≤ lamHalphaExp ∧ lamHalphaExp ≤ 656.48

theorem halpha_within_error_bar :
    (656.45 ≤ lamHalpha ∧ lamHalpha ≤ 656.48) ∧ |lamHalpha - lamHalphaExp| ≤ 0.03 := by
  obtain ⟨a, b⟩ := halpha_theory_bounds
  obtain ⟨c1, c2⟩ := lamHalphaExp_bar
  refine ⟨⟨by linarith, by linarith⟩, ?_⟩
  rw [abs_le]; constructor <;> linarith

end WikiPhysics.PrincipalQuantumNumber
