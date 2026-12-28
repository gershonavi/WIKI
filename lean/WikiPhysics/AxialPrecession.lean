import WikiPhysics.Basic

/-!
# Precession of the equinoxes (נקיפת נקודות השוויון)

Checks of the derivations and worked numbers in the article.

Exact statements:
* `mean_torque`: the derivative of `k (3/2 sin²ε - 1)` with respect to `ε` is `3 k sin ε cos ε`
  (with `k = GM(C-A)/(2r³)` this is `(3/2) GM(C-A)/r³ sin ε cos ε`);
* `precession_rate`: `C ω sin ε ψ' = (3/2) k₀ (C-A) sin ε cos ε` gives `ψ' = (3/2) k₀ ((C-A)/C) cos ε/ω`.

Numbers:
* `sun_rate`: 15.9–16.0 arcseconds per year from the Sun; `moon_rate`: 34.7 for a circular lunar orbit in the ecliptic,
  34.4–34.5 with the factor for the eccentricity 0.0549 and the inclination 5.145° (`sin² i = 0.00804` is an input);
* `period`, `one_degree`, `zodiac`, `year_difference`, `moment_of_inertia`, `climate_period`.
  `cos 23.4393° = 0.91748` is an input.

Experiment (one axiom):
* `prec` with `prec_bar`: general precession, 50.29 arcseconds per year (5028.796 per century, looked up). The measurement is far more precise; the bar
  `±0.2` is **ours**, wide enough to cover the planetary contribution (about 0.1) that the lunisolar formula omits.
* `lunisolar_within_error_bar`: Sun plus Moon give 50.3–50.5, inside;
* `ptolemy_outside_error_bar`: 36 is excluded; `sun_alone_outside_error_bar`: so is the Sun alone.

Not checked here: MacCullagh's formula, the orbit average, positions of the pole stars, nutation.
* `maccullagh`: summing the quadrupole term gives GM(C − A)(3cos²θ − 1)/(2r³); `angular_momentum_share`; `mars_rate` (rounded inputs, from memory); `catalogue_shift`.
* The value 50.288 arcseconds per year (5028.796 per century, Capitaine et al. 2003, as quoted in the English article) was looked up.
-/

namespace WikiPhysics.AxialPrecession

noncomputable section

theorem mean_torque (k ε : ℝ) :
    HasDerivAt (fun x => k * (3 / 2 * Real.sin x ^ 2 - 1)) (3 * k * Real.sin ε * Real.cos ε) ε := by
  have h1 := (Real.hasDerivAt_sin ε).pow 2
  have h2 := ((h1.const_mul (3 / 2)).sub_const 1).const_mul k
  refine h2.congr_deriv ?_
  norm_num
  ring

theorem precession_rate (k0 A C w s cs psi : ℝ) (hC : C ≠ 0) (hw : w ≠ 0) (hs : s ≠ 0)
    (h : C * w * s * psi = 3 / 2 * k0 * (C - A) * s * cs) :
    psi = 3 / 2 * k0 * ((C - A) / C) * cs / w := by
  have h2 : s * (C * w * psi) = s * (3 / 2 * k0 * (C - A) * cs) := by linear_combination h
  have h3 := mul_left_cancel₀ hs h2
  rw [eq_div_iff hw]
  field_simp
  linear_combination 2 * h3

/-- Rate in arcseconds per year for a body with `GM/r³ = k0`. -/
def rate (k0 : ℝ) : ℝ :=
  3 / 2 * k0 * 0.0032737949 * 0.91748 / 7.292115e-5 * 31557600 * (648000 / Real.pi)

theorem rate_bounds (k0 lo hi : ℝ)
    (h1 : lo * 3.1416 < 3 / 2 * k0 * 0.0032737949 * 0.91748 / 7.292115e-5 * 31557600 * 648000)
    (h2 : 3 / 2 * k0 * 0.0032737949 * 0.91748 / 7.292115e-5 * 31557600 * 648000 < hi * 3.1415)
    (hlo : 0 < lo) (hhi : 0 < hi) : lo < rate k0 ∧ rate k0 < hi := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have e : rate k0 = 3 / 2 * k0 * 0.0032737949 * 0.91748 / 7.292115e-5 * 31557600 * 648000 / Real.pi := by
    unfold rate; ring
  have a1 : lo * Real.pi < lo * 3.1416 := mul_lt_mul_of_pos_left p2 hlo
  have a2 : hi * 3.1415 < hi * Real.pi := mul_lt_mul_of_pos_left p1 hhi
  rw [e]
  constructor
  · rw [lt_div_iff₀ Real.pi_pos]; linarith
  · rw [div_lt_iff₀ Real.pi_pos]; linarith

def kSun : ℝ := 1.3271244e20 / (1.495978707e11) ^ 3
def kMoon : ℝ := 4.9028e12 / (3.84399e8) ^ 3
/-- Reduction for the inclination of the lunar orbit; the eccentricity factor `(1-e²)^{-3/2}` lies in `(1.0045, 1.0046)`. -/
def kMoonCorrected : ℝ := kMoon * (1 - 3 / 2 * 0.00804) * 1.00454

theorem sun_rate : 15.9 < rate kSun ∧ rate kSun < 16.0 := by
  apply rate_bounds <;> (try unfold kSun) <;> norm_num

theorem moon_rate_circular : 34.7 < rate kMoon ∧ rate kMoon < 34.8 := by
  apply rate_bounds <;> (try unfold kMoon) <;> norm_num

theorem moon_rate : 34.4 < rate kMoonCorrected ∧ rate kMoonCorrected < 34.5 := by
  apply rate_bounds <;> (try unfold kMoonCorrected kMoon) <;> norm_num

theorem period : (25770 : ℝ) < 1296000 / 50.29 ∧ (1296000 / 50.29 : ℝ) < 25771 := by norm_num
theorem one_degree : (71.5 : ℝ) < 3600 / 50.29 ∧ (3600 / 50.29 : ℝ) < 71.6 := by norm_num
theorem zodiac : (30.0 : ℝ) < 2150 * 50.29 / 3600 ∧ (2150 * 50.29 / 3600 : ℝ) < 30.1 := by norm_num
theorem year_difference : (20.4 : ℝ) < 50.29 / 1296000 * 365.25 * 24 * 60 ∧
    (50.29 / 1296000 * 365.25 * 24 * 60 : ℝ) < 20.5 := by norm_num
theorem moment_of_inertia : (0.330 : ℝ) < 0.0010826 / 0.0032738 ∧ (0.0010826 / 0.0032738 : ℝ) < 0.331 ∧
    (0.331 : ℝ) < 0.4 := by norm_num
theorem climate_period : (20.9 : ℝ) < 1 / (1 / 25.77 + 1 / 112) ∧ (1 / (1 / 25.77 + 1 / 112) : ℝ) < 21 := by norm_num

/-! ## Measurement -/

axiom prec : ℝ
axiom prec_bar : (pm 50.29 0.2).mem prec

theorem lunisolar_within_error_bar : (pm 50.29 0.2).mem (rate kSun + rate kMoonCorrected) := by
  have s : 15.94 < rate kSun ∧ rate kSun < 15.96 := by
    apply rate_bounds <;> (try unfold kSun) <;> norm_num
  have m : 34.44 < rate kMoonCorrected ∧ rate kMoonCorrected < 34.47 := by
    apply rate_bounds <;> (try unfold kMoonCorrected kMoon) <;> norm_num
  obtain ⟨s1, s2⟩ := s
  obtain ⟨m1, m2⟩ := m
  constructor
  · show (50.29 - 0.2 : ℝ) ≤ _; linarith
  · show _ ≤ (50.29 + 0.2 : ℝ); linarith

theorem ptolemy_outside_error_bar : 36 < prec := by
  have h : (50.29 - 0.2 : ℝ) ≤ prec := prec_bar.1
  linarith

theorem sun_alone_outside_error_bar : rate kSun < prec := by
  have h : (50.29 - 0.2 : ℝ) ≤ prec := prec_bar.1
  have h2 := sun_rate.2
  linarith

theorem maccullagh (k A C s c : ℝ) (h : s ^ 2 + c ^ 2 = 1) :
    -(k / 2) * (2 * A + C - 3 * (A * s ^ 2 + C * c ^ 2)) = k * (C - A) / 2 * (3 * c ^ 2 - 1) := by
  linear_combination (3 * k * A / 2) * h
theorem angular_momentum_share : |(5.7e21 * 3.156e7 : ℝ) - 1.8e29| < 0.01e29 ∧ |(5.86e33 / 1.8e29 : ℝ) - 32600| < 100 := by
  constructor <;> (rw [abs_lt]; constructor <;> norm_num)
theorem mars_rate : |(15.95 * (1.64 * 0.986 * 1.026) / 3.54 : ℝ) - 7.5| < 0.1 := by rw [abs_lt]; constructor <;> norm_num
theorem catalogue_shift : |(50.29 * 0.39778 : ℝ) - 20.0| < 0.01 ∧ |(20.0 * 25 / 60 : ℝ) - 8.3| < 0.05 := by
  constructor <;> (rw [abs_lt]; constructor <;> norm_num)

end

end WikiPhysics.AxialPrecession
