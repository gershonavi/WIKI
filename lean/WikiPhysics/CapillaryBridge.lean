import WikiPhysics.Basic

/-!
# Capillary bridge (גשר נימי)

**Experimental axiom (one, historical):** Plateau (1873) found that a liquid cylinder
spanning two supports becomes unstable when its length exceeds between 3.13 and 3.18
times its diameter. The bar `[3.13, 3.18]` is Plateau's own interval. The
Rayleigh–Plateau theory predicts the exact ratio `π`; `rayleigh_within_error_bar`
proves `π ∈ [3.13, 3.18]`.

Exact checks of the article's derivations:
* `catenoid_first_integral`: for `y = a cosh(x/a)`, `y/√(1+y'²) = a` — the catenoid
  has zero Laplace pressure and the same axial force `2πγa` in every cross-section;
* `axial_force_cylinder`, `axial_force_sphere`: with the axial force
  `F = 2πγ y/√(1+y'²) − π Δp y²` evaluated where `y' = 0`, a cylinder (`Δp = γ/r`)
  pulls with `F = πγr`, a sphere (`Δp = 2γ/R`) exerts **zero** force — the point of the
  Plateau sequence where attraction turns into repulsion;
* `rayleigh_area_change`: the constant-volume area change of a perturbed cylinder,
  `2π(−ε²/(4r₀) + r₀ε²k²/4) = (πε²/(2r₀))(k²r₀² − 1)`, and `rayleigh_unstable`: it is
  negative when `k r₀ < 1`; `long_bridge_has_unstable_mode`: if `L > 2πr₀` the
  longest admissible mode `k = 2π/L` has `k r₀ < 1`;
* numbers of the worked examples: AFM tip force `4π·0.072·20 nm ∈ (18.0, 18.2) nN`,
  sand-grain force/weight ratio `3γ/(2ρgR²) ∈ (66, 67)`, plate film force `14.4 N`.
These numerical examples are evaluations with textbook inputs, not comparisons with a
measurement.
-/

namespace WikiPhysics.CapillaryBridge

open WikiPhysics

/-- Catenoid: `y/√(1+y'²) = a` for `y = a cosh(x/a)`. -/
theorem catenoid_first_integral (a x : ℝ) (ha : 0 < a) :
    a * Real.cosh (x / a) / Real.sqrt (1 + Real.sinh (x / a) ^ 2) = a := by
  have hc : 0 < Real.cosh (x / a) := Real.cosh_pos _
  have h2 : 1 + Real.sinh (x / a) ^ 2 = Real.cosh (x / a) ^ 2 := by
    rw [Real.cosh_sq]; ring
  rw [h2, Real.sqrt_sq hc.le]
  field_simp

/-- The catenoid profile has slope `sinh(x/a)`. -/
theorem catenoid_slope (a x : ℝ) (ha : 0 < a) :
    HasDerivAt (fun s => a * Real.cosh (s / a)) (Real.sinh (x / a)) x := by
  have ha' : a ≠ 0 := ha.ne'
  have h1 : HasDerivAt (fun s : ℝ => s / a) (1 / a) x := (hasDerivAt_id' x).div_const a
  have h2 := (Real.hasDerivAt_cosh (x / a)).comp x h1
  have h3 : HasDerivAt (fun s => a * Real.cosh (s / a)) (a * (Real.sinh (x / a) * (1 / a))) x :=
    h2.const_mul a
  convert h3 using 1
  field_simp

/-- Axial force at a cylindrical bridge: `2πγr − πr²(γ/r) = πγr`. -/
theorem axial_force_cylinder (γ r : ℝ) (hr : r ≠ 0) :
    2 * Real.pi * γ * r - Real.pi * r ^ 2 * (γ / r) = Real.pi * γ * r := by
  field_simp
  try ring

/-- Axial force at the equator of a spherical bridge: `2πγR − πR²(2γ/R) = 0`. -/
theorem axial_force_sphere (γ R : ℝ) (hR : R ≠ 0) :
    2 * Real.pi * γ * R - Real.pi * R ^ 2 * (2 * γ / R) = 0 := by
  field_simp
  try ring

/-- Constant-volume area change (per unit length) of `r = r₀ + δ + ε cos kx`. -/
theorem rayleigh_area_change (ε k r0 : ℝ) (hr : r0 ≠ 0) :
    2 * Real.pi * (-(ε ^ 2 / (4 * r0)) + r0 * ε ^ 2 * k ^ 2 / 4)
      = Real.pi * ε ^ 2 / (2 * r0) * (k ^ 2 * r0 ^ 2 - 1) := by
  field_simp
  try ring

/-- Long-wave modes (`k r₀ < 1`) lower the area: the cylinder is unstable to them. -/
theorem rayleigh_unstable (ε k r0 : ℝ) (hr : 0 < r0) (hk : 0 ≤ k) (hε : ε ≠ 0)
    (hkr : k * r0 < 1) :
    Real.pi * ε ^ 2 / (2 * r0) * (k ^ 2 * r0 ^ 2 - 1) < 0 := by
  have hε2 : 0 < ε ^ 2 := lt_of_le_of_ne (sq_nonneg ε) (Ne.symm (pow_ne_zero 2 hε))
  have h1 : 0 < Real.pi * ε ^ 2 / (2 * r0) :=
    div_pos (mul_pos Real.pi_pos hε2) (by linarith)
  have h2 : k ^ 2 * r0 ^ 2 - 1 < 0 := by
    have h0 : 0 ≤ k * r0 := mul_nonneg hk hr.le
    have h3 : (k * r0) ^ 2 < 1 := by nlinarith
    have h4 : k ^ 2 * r0 ^ 2 = (k * r0) ^ 2 := by ring
    linarith
  exact mul_neg_of_pos_of_neg h1 h2

/-- A bridge longer than its circumference admits the unstable mode `k = 2π/L`. -/
theorem long_bridge_has_unstable_mode (L r0 : ℝ) (hr : 0 < r0) (hL : 2 * Real.pi * r0 < L) :
    2 * Real.pi / L * r0 < 1 := by
  have hLpos : 0 < L := by nlinarith [mul_pos Real.pi_pos hr]
  rw [div_mul_eq_mul_div, div_lt_one hLpos]; linarith

/-- Plateau 1873: the limit of stability lies between 3.13 and 3.18 (length/diameter). -/
axiom plateau_ratio : ℝ
noncomputable def plateauBar : Bar := ⟨3.13, 3.18⟩
axiom plateau_ratio_bar : plateauBar.mem plateau_ratio

/-- Rayleigh–Plateau theory: `L/(2r₀) = π` lies inside Plateau's interval. -/
theorem rayleigh_within_error_bar : plateauBar.mem Real.pi := by
  have p1 := Real.pi_gt_d2
  have p2 := Real.pi_lt_d2
  show (3.13:ℝ) ≤ Real.pi ∧ Real.pi ≤ 3.18
  constructor <;> linarith

/-- AFM tip, `R = 20 nm`, water `γ = 0.072 N/m`: `F = 4πγR ∈ (1.80, 1.82)·10⁻⁸ N`. -/
theorem afm_force :
    (1.80e-8:ℝ) < 4 * Real.pi * 0.072 * 20e-9 ∧ 4 * Real.pi * 0.072 * 20e-9 < (1.82e-8:ℝ) := by
  have p1 := Real.pi_gt_d2
  have p2 := Real.pi_lt_d2
  constructor <;> nlinarith

/-- Force/weight for two sand grains: `2πγR / (ρ·(4/3)πR³·g) = 3γ/(2ρgR²)`. -/
theorem sand_ratio_formula (γ ρ g R : ℝ) (hρ : ρ ≠ 0) (hg : g ≠ 0) (hR : R ≠ 0) :
    2 * Real.pi * γ * R / (ρ * (4 / 3 * Real.pi * R ^ 3) * g) = 3 * γ / (2 * ρ * g * R ^ 2) := by
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  try ring

theorem sand_ratio_value :
    (66:ℝ) < 3 * 0.072 / (2 * 2650 * 9.81 * (0.25e-3) ^ 2) ∧
      3 * 0.072 / (2 * 2650 * 9.81 * (0.25e-3) ^ 2) < (67:ℝ) := by
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

/-- Water film 1 µm thick between plates of 1 cm²: `(2γ/d)·A = 14.4 N`. -/
theorem plate_force : 2 * (0.072:ℝ) / 1e-6 * 1e-4 = 14.4 := by norm_num

end WikiPhysics.CapillaryBridge
