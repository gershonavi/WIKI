import WikiPhysics.Basic

/-!
# Rare-earth elements — יסודות אדמה נדירים

Checks of the worked numbers in the article.

* `gJ`: the Landé factor g_J = 1 + [J(J+1) + S(S+1) − L(L+1)]/(2J(J+1)).
* `nd_g`, `gd_g`, `dy_g`: Hund's-rule ground terms Nd³⁺ (4f³: S = 3/2, L = 6, J = 9/2) gives g = 8/11,
  Gd³⁺ (4f⁷: S = 7/2, L = 0, J = 7/2) gives g = 2, Dy³⁺ (4f⁹: S = 5/2, L = 5, J = 15/2) gives g = 4/3.
* `nd_mu`, `gd_mu`, `dy_mu`: the effective moments g_J √(J(J+1)) are 3.61–3.62, 7.93–7.94 and
  10.64–10.65 Bohr magnetons.
* `hund_L`: the orbital sums 3+2+1 = 6 (f³) and 3+2+1+0+(−1)+(−2)+(−3)+3+2 = 5 (f⁹).
* `contraction`: (1.032 − 0.861)/1.032 is between 16.5 % and 16.6 % (La³⁺ → Lu³⁺).
* `separation_stages`: with a per-stage separation factor 2.5, seven ideal stages give 610 < 999 and
  eight give 1525.9 > 999, so a 1:1 mixture needs eight stages to reach 99.9 %.
* `photon_energies`: hc/λ = 1239.84 eV·nm/λ gives 2.025–2.027 eV at 612 nm (Eu³⁺ red) and
  2.274–2.276 eV at 545 nm (Tb³⁺ green); hc in eV·nm is computed from the exact SI h, c, e.
* `cerium_vs_copper`: 66.5 ppm against 60 ppm.

No experimental axiom: radii, abundances and wavelengths are nominal values written as plain numbers;
the separation factor 2.5 is illustrative.
-/

namespace WikiPhysics.RareEarthElements

noncomputable section

open Real

def gJ (S L J : ℝ) : ℝ := 1 + (J * (J + 1) + S * (S + 1) - L * (L + 1)) / (2 * J * (J + 1))

theorem nd_g : gJ (3 / 2) 6 (9 / 2) = 8 / 11 := by unfold gJ; norm_num
theorem gd_g : gJ (7 / 2) 0 (7 / 2) = 2 := by unfold gJ; norm_num
theorem dy_g : gJ (5 / 2) 5 (15 / 2) = 4 / 3 := by unfold gJ; norm_num

theorem hund_L : (3 : ℤ) + 2 + 1 = 6 ∧ (3 : ℤ) + 2 + 1 + 0 + (-1) + (-2) + (-3) + 3 + 2 = 5 := by
  constructor <;> norm_num

theorem nd_mu :
    (3.61 : ℝ) < 8 / 11 * Real.sqrt (9 / 2 * (9 / 2 + 1)) ∧
      8 / 11 * Real.sqrt (9 / 2 * (9 / 2 + 1)) < (3.62 : ℝ) := by
  have h1 : (4.97 : ℝ) < Real.sqrt (9 / 2 * (9 / 2 + 1)) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : Real.sqrt (9 / 2 * (9 / 2 + 1)) < (4.975 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> linarith

theorem gd_mu :
    (7.93 : ℝ) < 2 * Real.sqrt (7 / 2 * (7 / 2 + 1)) ∧ 2 * Real.sqrt (7 / 2 * (7 / 2 + 1)) < (7.94 : ℝ) := by
  have h1 : (3.965 : ℝ) < Real.sqrt (7 / 2 * (7 / 2 + 1)) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : Real.sqrt (7 / 2 * (7 / 2 + 1)) < (3.97 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> linarith

theorem dy_mu :
    (10.64 : ℝ) < 4 / 3 * Real.sqrt (15 / 2 * (15 / 2 + 1)) ∧
      4 / 3 * Real.sqrt (15 / 2 * (15 / 2 + 1)) < (10.65 : ℝ) := by
  have h1 : (7.981 : ℝ) < Real.sqrt (15 / 2 * (15 / 2 + 1)) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : Real.sqrt (15 / 2 * (15 / 2 + 1)) < (7.9875 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> linarith

theorem contraction :
    (0.165 : ℝ) < (1.032 - 0.861) / 1.032 ∧ (1.032 - 0.861) / 1.032 < (0.166 : ℝ) := by
  constructor <;> norm_num

theorem separation_stages : (2.5 : ℝ) ^ 7 < 999 ∧ (999 : ℝ) < 2.5 ^ 8 := by
  constructor <;> norm_num

/-- hc/e in eV·nm from the exact SI constants. -/
def hc_eVnm : ℝ := h * c / e * 1e9

theorem photon_energies :
    (2.025 : ℝ) < hc_eVnm / 612 ∧ hc_eVnm / 612 < 2.027 ∧
      (2.274 : ℝ) < hc_eVnm / 545 ∧ hc_eVnm / 545 < 2.276 := by
  unfold hc_eVnm h c e
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem cerium_vs_copper : (60 : ℝ) < 66.5 := by norm_num

end

end WikiPhysics.RareEarthElements
