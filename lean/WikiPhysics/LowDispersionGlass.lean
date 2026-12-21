import WikiPhysics.Basic

/-!
# Low-dispersion glass — Abbe numbers, partial dispersion, secondary spectrum

* Experimental axiom: the catalogue refractive index of Schott N-BK7 at the helium d line
  (587.5618 nm), n_d = 1.51680. Honest note: the catalogue gives five decimals, so the bar
  ±0.000005 is a rounding bar, not a measurement uncertainty.
* Within: the six-term Sellmeier formula of N-BK7 (coefficients fitted by the maker over the
  whole transmission range) evaluated at 0.5875618 μm gives n_d = 1.5168000 (checked through
  bounds on n², avoiding the square root).
* Excluded: n_F and n_C of the same glass (1.52238, 1.51432) and n_d of N-FK51A (1.48656).
* Calculations: Abbe numbers and relative partial dispersions from the Sellmeier values;
  the secondary spectrum Δf/f = ΔP/ΔV of an N-BK7/N-F2 achromat (≈ 1/1961, the "about 1/2000"
  of the article) and of an N-FK51A/N-F2 doublet (≈ 1/3773); the power split of an achromat.
-/

namespace WikiPhysics.LowDispersionGlass

/-- N-BK7 Sellmeier n² at λ² (μm²). -/
noncomputable def sBK7 (l2 : ℝ) : ℝ :=
  1 + 1.03961212 * l2 / (l2 - 0.00600069867) + 0.231792344 * l2 / (l2 - 0.0200179144)
    + 1.01046945 * l2 / (l2 - 103.560653)

axiom ndBK7 : ℝ
axiom schott_nd : (pm 1.51680 0.000005).mem ndBK7

lemma sqrt_between {x a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h1 : a ^ 2 < x) (h2 : x < b ^ 2) :
    a < Real.sqrt x ∧ Real.sqrt x < b := by
  constructor
  · have := Real.sqrt_lt_sqrt (sq_nonneg a) h1
    rwa [Real.sqrt_sq ha] at this
  · have := Real.sqrt_lt_sqrt (by nlinarith [sq_nonneg a]) h2
    rwa [Real.sqrt_sq hb] at this

theorem sellmeier_square_bounds :
    (1.516799 : ℝ) ^ 2 < sBK7 (0.5875618 ^ 2) ∧ sBK7 (0.5875618 ^ 2) < (1.516801 : ℝ) ^ 2 := by
  unfold sBK7; constructor <;> norm_num

theorem sellmeier_within_error_bar : (pm 1.51680 0.000005).mem (Real.sqrt (sBK7 (0.5875618 ^ 2))) := by
  obtain ⟨h1, h2⟩ := sellmeier_square_bounds
  obtain ⟨a, b⟩ := sqrt_between (by norm_num) (by norm_num) h1 h2
  unfold pm Bar.mem; constructor <;> linarith

theorem nF_excluded : ¬ (pm 1.51680 0.000005).mem (1.52238 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨_, h⟩; norm_num at h

theorem nC_excluded : ¬ (pm 1.51680 0.000005).mem (1.51432 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨h, _⟩; norm_num at h

theorem fk51a_excluded : ¬ (pm 1.51680 0.000005).mem (1.48656 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨h, _⟩; norm_num at h

/-- Abbe number (n_d − 1)/(n_F − n_C) with the Sellmeier values of N-BK7. -/
theorem abbe_bk7 :
    (64.1 : ℝ) < (1.5168000 - 1) / (1.5223763 - 1.5143223) ∧
      (1.5168000 - 1 : ℝ) / (1.5223763 - 1.5143223) < 64.3 := by
  constructor <;> norm_num

/-- Secondary spectrum ΔP/ΔV, P = P_d,C. -/
theorem secondary_spectrum :
    (1950 : ℝ) < (64.1673 - 36.4309) / (0.307637 - 0.293493) ∧
      (64.1673 - 36.4309 : ℝ) / (0.307637 - 0.293493) < 1975 ∧
      (3750 : ℝ) < (84.4680 - 36.4309) / (0.306224 - 0.293493) ∧
      (84.4680 - 36.4309 : ℝ) / (0.306224 - 0.293493) < 3790 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Achromat power split φ₁ = φ V₁/(V₁ − V₂), φ₂ = −φ V₂/(V₁ − V₂); they add to φ. -/
theorem power_split (φ V1 V2 : ℝ) (h : V1 - V2 ≠ 0) :
    φ * V1 / (V1 - V2) + (-(φ * V2) / (V1 - V2)) = φ ∧
      (φ * V1 / (V1 - V2)) / V1 + (-(φ * V2) / (V1 - V2)) / V2 = 0 ∨ V1 = 0 ∨ V2 = 0 := by
  by_cases h1 : V1 = 0
  · right; left; exact h1
  by_cases h2 : V2 = 0
  · right; right; exact h2
  left
  constructor
  · field_simp; ring
  · field_simp; ring

end WikiPhysics.LowDispersionGlass
