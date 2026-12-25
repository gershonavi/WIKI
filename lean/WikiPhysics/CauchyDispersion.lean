import WikiPhysics.Basic

/-!
# Cauchy's equation (משוואת קושי, אופטיקה)

**Experimental axioms (with our bars):** the refractive index at the helium d line
(λ = 587.5618 nm) of
* Schott N-BK7, catalogue value `n_d = 1.51680`; bar `± 0.0001` is ours (melt tolerances
  are of this order), not a published uncertainty;
* fused silica, `n_d = 1.45846` (Malitson's Sellmeier fit); bar `± 0.0001` is ours.

Theorems:
* `bk7_within_error_bar`: the two-term Cauchy law with `A = 1.5046`, `B = 0.00420 µm²`
  gives `n_d ∈` the BK7 bar;
* `silica_table_outside_error_bar`: the fused-silica row quoted in the English article
  (`A = 1.4580`, `B = 0.00354`) gives `n_d ≈ 1.4683`, outside the silica bar — its `A` is
  the index itself, not the Cauchy constant;
* `silica_corrected_within_error_bar`: the least-squares fit `A = 1.4483`, `B = 0.00351`
  (our fit to Malitson's formula over 0.4–0.7 µm) lands in the bar;
* `group_index`: `d/dλ (A + B/λ²) = −2B/λ³`, so `n_g = n − λ dn/dλ = A + 3B/λ²`;
* `abbe_cauchy`: the Cauchy BK7 Abbe number `(n_d−1)/(B(1/λ_F² − 1/λ_C²)) ∈ (64.4, 64.5)`
  (the catalogue value is 64.17: the two-term law is slightly off);
* `sellmeier_term`: `λ²/(λ²−C) = 1 + C/(λ²−C)`, the first step of expanding Sellmeier's law
  into Cauchy's series.
-/

namespace WikiPhysics.CauchyDispersion

open WikiPhysics

noncomputable def cauchy (A B l : ℝ) : ℝ := A + B / l ^ 2

axiom nd_bk7 : ℝ
noncomputable def bk7Bar : Bar := pm 1.51680 0.0001
axiom nd_bk7_bar : bk7Bar.mem nd_bk7

axiom nd_silica : ℝ
noncomputable def silicaBar : Bar := pm 1.45846 0.0001
axiom nd_silica_bar : silicaBar.mem nd_silica

theorem bk7_within_error_bar : bk7Bar.mem (cauchy 1.5046 0.00420 0.5875618) := by
  show (1.51680:ℝ) - 0.0001 ≤ 1.5046 + 0.00420 / 0.5875618 ^ 2 ∧
    (1.5046:ℝ) + 0.00420 / 0.5875618 ^ 2 ≤ 1.51680 + 0.0001
  constructor <;> norm_num

theorem silica_table_outside_error_bar : silicaBar.hi < cauchy 1.4580 0.00354 0.5875618 := by
  show (1.45846:ℝ) + 0.0001 < 1.4580 + 0.00354 / 0.5875618 ^ 2
  norm_num

theorem silica_corrected_within_error_bar : silicaBar.mem (cauchy 1.4483 0.00351 0.5875618) := by
  show (1.45846:ℝ) - 0.0001 ≤ 1.4483 + 0.00351 / 0.5875618 ^ 2 ∧
    (1.4483:ℝ) + 0.00351 / 0.5875618 ^ 2 ≤ 1.45846 + 0.0001
  constructor <;> norm_num

theorem cauchy_deriv (A B l : ℝ) (hl : l ≠ 0) :
    HasDerivAt (fun x => A + B / x ^ 2) (-2 * B / l ^ 3) l := by
  have h1 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * l) l := by
    simpa using hasDerivAt_pow 2 l
  have h2 := (h1.inv (pow_ne_zero 2 hl)).const_mul B
  have h3 := h2.const_add A
  convert h3 using 1
  · funext x; simp [div_eq_mul_inv]
  · field_simp; ring

theorem group_index (A B l : ℝ) (hl : l ≠ 0) :
    (A + B / l ^ 2) - l * (-2 * B / l ^ 3) = A + 3 * B / l ^ 2 := by
  field_simp; ring

theorem abbe_cauchy :
    (64.4:ℝ) < (1.5046 + 0.0042 / 0.5875618 ^ 2 - 1) / (0.0042 * (1 / 0.4861327 ^ 2 - 1 / 0.6562725 ^ 2)) ∧
      (1.5046 + 0.0042 / 0.5875618 ^ 2 - 1) / (0.0042 * (1 / 0.4861327 ^ 2 - 1 / (0.6562725:ℝ) ^ 2)) < 64.5 := by
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

theorem sellmeier_term (l C : ℝ) (h : l ^ 2 - C ≠ 0) : l ^ 2 / (l ^ 2 - C) = 1 + C / (l ^ 2 - C) := by
  field_simp; ring

end WikiPhysics.CauchyDispersion
