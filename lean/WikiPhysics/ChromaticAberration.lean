import WikiPhysics.Basic

/-!
# Chromatic aberration — סטייה כרומטית

Checks of the derivations and worked examples of the article.

* **Experimental axiom (bar is ours).** The catalogue refractive index of the flint glass Schott
  N-F2 at the helium d line (587.5618 nm), n_d = 1.62005. The catalogue gives five decimals, so the
  bar ±0.000005 is a rounding bar, not a measurement uncertainty.
* **Within.** The maker's three-term Sellmeier formula of N-F2 at 0.5875618 μm gives
  n_d = 1.6200531, inside the bar (checked through bounds on n², without the square root).
  Excluded: n_F = 1.63208 and n_C = 1.61506 of the same glass, so the bar resolves the dispersion.
* **Thin lens.** `focal_shift_general`: for 1/f = (n − 1)K the focal lengths at two indices obey
  f_C − f_F = f_d (n_F − n_C)/(n_d − 1) · (f_F f_C)/f_d², i.e. Δf ≈ f/V. Numbers: an N-BK7 singlet with
  f_d = 100 mm has f_F = 98.93 mm, f_C = 100.48 mm, Δf = 1.55 mm.
* **Circle of least confusion.** The two cones of aperture D meet at the harmonic mean of f_F and f_C,
  where the blur diameter is D (f_C − f_F)/(f_C + f_F); for D = 25 mm it is 0.194 mm.
* **Achromatic doublet.** `achromat_split`: φ₁ = φV₁/(V₁ − V₂), φ₂ = −φV₂/(V₁ − V₂) give
  φ₁ + φ₂ = φ and φ₁/V₁ + φ₂/V₂ = 0. Numbers for N-BK7/N-F2 and f = 100 mm: f₁ = 43.23 mm,
  f₂ = −76.13 mm; secondary spectrum f/1961.
* **Huygens condition.** `huygens_condition`: two thin lenses of one glass, 1/F = φ₁ + φ₂ − dφ₁φ₂ with
  φᵢ = (n − 1)Kᵢ; the derivative of 1/F with respect to n vanishes iff φ₁ + φ₂ = 2dφ₁φ₂, i.e.
  d = (f₁ + f₂)/2. Example f₁ = 30 mm, f₂ = 10 mm: d = 20 mm and F = 15 mm.
* **Diffractive lens.** Abbe number λ_d/(λ_F − λ_C) = −3.453; the hybrid achromat puts 94.9 % of
  the power in the glass and 5.1 % in the diffractive surface.
* **Electron lens.** δ = C_c α ΔE/E for C_c = 1.2 mm, α = 10 mrad, ΔE = 1 eV, E = 200 keV is 0.06 nm
  (illustrative values chosen in the article, not measured data).
-/

namespace WikiPhysics.ChromaticAberration

/-- Schott N-F2 Sellmeier n² at λ² (λ in μm). -/
noncomputable def sF2 (l2 : ℝ) : ℝ :=
  1 + 1.39757037 * l2 / (l2 - 0.00995906143) + 0.159201403 * l2 / (l2 - 0.0546931752)
    + 1.2686543 * l2 / (l2 - 119.248346)

axiom nd_F2 : ℝ
/-- Catalogue n_d of N-F2, five decimals; the rounding bar ±0.000005 is ours. -/
axiom nd_F2_bar : (pm 1.62005 0.000005).mem nd_F2

lemma sqrt_between {x a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h1 : a ^ 2 < x) (h2 : x < b ^ 2) :
    a < Real.sqrt x ∧ Real.sqrt x < b := by
  constructor
  · have := Real.sqrt_lt_sqrt (sq_nonneg a) h1
    rwa [Real.sqrt_sq ha] at this
  · have := Real.sqrt_lt_sqrt (by nlinarith [sq_nonneg a]) h2
    rwa [Real.sqrt_sq hb] at this

theorem sellmeier_square_bounds :
    (1.620050 : ℝ) ^ 2 < sF2 (0.5875618 ^ 2) ∧ sF2 (0.5875618 ^ 2) < (1.620054 : ℝ) ^ 2 := by
  unfold sF2; constructor <;> norm_num

theorem sellmeier_within_error_bar :
    (pm 1.62005 0.000005).mem (Real.sqrt (sF2 (0.5875618 ^ 2))) := by
  obtain ⟨h1, h2⟩ := sellmeier_square_bounds
  obtain ⟨a, b⟩ := sqrt_between (by norm_num) (by norm_num) h1 h2
  unfold pm Bar.mem; constructor <;> linarith

theorem nF_excluded : ¬ (pm 1.62005 0.000005).mem (1.63208 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨_, h⟩; norm_num at h

theorem nC_excluded : ¬ (pm 1.62005 0.000005).mem (1.61506 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨h, _⟩; norm_num at h

/-! ## Single thin lens -/

/-- Focal length of a thin lens with shape factor K = 1/R₁ − 1/R₂. -/
noncomputable def focal (n K : ℝ) : ℝ := 1 / ((n - 1) * K)

/-- Exact focal shift: 1/f_F − 1/f_C = (n_F − n_C) K. -/
theorem power_difference (nF nC K : ℝ) (hF : (nF - 1) * K ≠ 0) (hC : (nC - 1) * K ≠ 0) :
    1 / focal nF K - 1 / focal nC K = (nF - nC) * K := by
  unfold focal; field_simp; ring

/-- With K chosen so that f_d = 100 mm for N-BK7 (n_d = 1.5168), f_F and f_C. -/
theorem bk7_singlet :
    let K : ℝ := 1 / ((1.5168 - 1) * 100)
    98.93 < focal 1.5223763 K ∧ focal 1.5223763 K < 98.94 ∧
      100.48 < focal 1.5143223 K ∧ focal 1.5143223 K < 100.49 := by
  intro K; unfold focal; simp only [K]; norm_num

/-- Δf = f_C − f_F ≈ 1.549 mm, and the estimate f/V ≈ 1.558 mm. -/
theorem bk7_focal_shift :
    (1.548 : ℝ) < 100 * (1.5168 - 1) / (1.5143223 - 1) - 100 * (1.5168 - 1) / (1.5223763 - 1) ∧
      100 * (1.5168 - 1) / (1.5143223 - 1) - 100 * (1.5168 - 1) / (1.5223763 - 1) < (1.551 : ℝ) ∧
      (1.558 : ℝ) < 100 / 64.1673 ∧ (100 : ℝ) / 64.1673 < 1.559 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- The blue and red cones (aperture D) have equal radii at z = 2 f_F f_C/(f_F + f_C). -/
theorem least_confusion_plane (fF fC : ℝ) (hF : 0 < fF) (hC : 0 < fC) :
    let z := 2 * fF * fC / (fF + fC)
    (z - fF) / fF = (fC - z) / fC ∧ (z - fF) / fF = (fC - fF) / (fC + fF) := by
  intro z
  have h1 : fF + fC ≠ 0 := by positivity
  have h2 : fC + fF ≠ 0 := by positivity
  simp only [z]; constructor <;> field_simp <;> ring

/-- Blur diameter for D = 25 mm: D (f_C − f_F)/(f_C + f_F) ≈ 0.194 mm. -/
theorem blur_example :
    (0.1940 : ℝ) < 25 * (100.48174 - 98.93251) / (100.48174 + 98.93251) ∧
      25 * (100.48174 - 98.93251) / (100.48174 + 98.93251) < (0.1945 : ℝ) := by
  constructor <;> norm_num

/-! ## Achromatic doublet -/

theorem achromat_split (φ V1 V2 : ℝ) (h1 : V1 ≠ 0) (h2 : V2 ≠ 0) (h : V1 - V2 ≠ 0) :
    φ * V1 / (V1 - V2) + (-(φ * V2) / (V1 - V2)) = φ ∧
      (φ * V1 / (V1 - V2)) / V1 + (-(φ * V2) / (V1 - V2)) / V2 = 0 := by
  constructor
  · field_simp; ring
  · field_simp; ring

/-- N-BK7 (V = 64.1673) + N-F2 (V = 36.4309), φ = 0.01 mm⁻¹: f₁ ≈ 43.23 mm, f₂ ≈ −76.13 mm. -/
theorem bk7_f2_doublet :
    (43.22 : ℝ) < 1 / (0.01 * 64.1673 / (64.1673 - 36.4309)) ∧
      1 / (0.01 * 64.1673 / (64.1673 - 36.4309)) < (43.23 : ℝ) ∧
      (-76.14 : ℝ) < 1 / (-(0.01 * 36.4309) / (64.1673 - 36.4309)) ∧
      1 / (-(0.01 * 36.4309) / (64.1673 - 36.4309)) < (-76.13 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Secondary spectrum Δf/f = ΔP/ΔV with P = P_d,C: about 1/1961, i.e. 0.051 mm at f = 100 mm. -/
theorem secondary_spectrum :
    (1955 : ℝ) < (64.1673 - 36.4309) / (0.307636 - 0.293490) ∧
      (64.1673 - 36.4309 : ℝ) / (0.307636 - 0.293490) < 1965 := by
  constructor <;> norm_num

/-! ## Huygens condition for two separated lenses of one glass -/

/-- Power of two thin lenses separated by d. -/
def pair (n K1 K2 d : ℝ) : ℝ :=
  (n - 1) * K1 + (n - 1) * K2 - d * ((n - 1) * K1) * ((n - 1) * K2)

/-- d/dn of the combined power: K₁ + K₂ − 2d(n − 1)K₁K₂. -/
theorem pair_deriv (K1 K2 d n : ℝ) :
    HasDerivAt (fun m => pair m K1 K2 d) (K1 + K2 - 2 * d * (n - 1) * K1 * K2) n := by
  have h : HasDerivAt (fun m : ℝ => (m - 1) * K1 + (m - 1) * K2 - d * K1 * K2 * (m - 1) ^ 2)
      (K1 + K2 - 2 * d * (n - 1) * K1 * K2) n := by
    have a : HasDerivAt (fun m : ℝ => m - 1) 1 n := (hasDerivAt_id n).sub_const 1
    have b := ((a.mul_const K1).add (a.mul_const K2)).sub ((a.pow 2).const_mul (d * K1 * K2))
    convert b using 1
    simp; ring
  convert h using 1
  funext m; unfold pair; ring

/-- Zero derivative (n ≠ 1) ⇔ φ₁ + φ₂ = 2dφ₁φ₂; with fᵢ = 1/φᵢ this is d = (f₁ + f₂)/2. -/
theorem huygens_condition (n K1 K2 d : ℝ) (hn : n - 1 ≠ 0) :
    K1 + K2 - 2 * d * (n - 1) * K1 * K2 = 0 ↔
      (n - 1) * K1 + (n - 1) * K2 = 2 * d * ((n - 1) * K1) * ((n - 1) * K2) := by
  constructor
  · intro h
    have : (n - 1) * (K1 + K2 - 2 * d * (n - 1) * K1 * K2) = 0 := by rw [h]; ring
    linarith [this]
  · intro h
    have : (n - 1) * (K1 + K2 - 2 * d * (n - 1) * K1 * K2) = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd h0 hn
    · exact h0

theorem huygens_distance (f1 f2 : ℝ) (h1 : f1 ≠ 0) (h2 : f2 ≠ 0) :
    1 / f1 + 1 / f2 = 2 * ((f1 + f2) / 2) * (1 / f1) * (1 / f2) := by
  field_simp; ring

/-- f₁ = 30 mm, f₂ = 10 mm, d = 20 mm: 1/F = 1/30 + 1/10 − 20/300 = 1/15. -/
theorem huygens_example :
    (30 + 10 : ℝ) / 2 = 20 ∧ (1 / 30 + 1 / 10 - 20 * (1 / 30) * (1 / 10) : ℝ) = 1 / 15 := by
  constructor <;> norm_num

/-! ## Diffractive element -/

/-- Abbe number of a diffractive surface, λ_d/(λ_F − λ_C) ≈ −3.453. -/
theorem diffractive_abbe :
    (-3.454 : ℝ) < 587.5618 / (486.1327 - 656.2725) ∧
      (587.5618 : ℝ) / (486.1327 - 656.2725) < -3.453 := by
  constructor <;> norm_num

/-- Hybrid achromat: glass share V₁/(V₁ − V_diff) ≈ 0.949, diffractive share ≈ 0.051. -/
theorem hybrid_split :
    (0.9489 : ℝ) < 64.1673 / (64.1673 + 3.4534) ∧ (64.1673 : ℝ) / (64.1673 + 3.4534) < 0.9490 ∧
      (0.0510 : ℝ) < 3.4534 / (64.1673 + 3.4534) ∧ (3.4534 : ℝ) / (64.1673 + 3.4534) < 0.0511 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-! ## Electron lens -/

/-- δ = C_c α ΔE/E: 1.2e-3 m · 1e-2 · (1/200000) = 6e-11 m. -/
theorem electron_blur : (1.2e-3 : ℝ) * 1e-2 * (1 / 200000) = 6e-11 := by norm_num

end WikiPhysics.ChromaticAberration
