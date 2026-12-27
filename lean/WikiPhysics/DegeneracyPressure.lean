import WikiPhysics.Basic

/-!
# Degeneracy pressure (לחץ ניוון)

Checks of the derivations and worked numbers in the article.

Exact statements:
* `box_energy`, `box_force`: six electrons in a 1D box have energy `28 E₁`, and `-dE/dL = 2E/L`
  for `E = a/L²`.
* `density_integral`, `pressure_nonrel`, `pressure_rel`: the momentum integrals
  `n = 8π p_F³/(3h³)`, `P = n p_F²/(5m)` and `P = n p_F c/4`.
* `star_energy_min`: `A/R² - B/R` is smallest at `R = 2A/B`.

Numbers:
* `box_E1`: `E₁ ∈ (0.376, 0.3761)` eV for `L = 1` nm; `box_force_num`: `56 E₁/L ∈ (3.37, 3.38)` nN;
* `copper_kF`, `copper_EF`, `copper_P`: any `k > 0` with `k³ = 3π² n` has `k ∈ (1.359, 1.360)·10¹⁰`,
  `E_F ∈ (7.03, 7.06)` eV and `P ∈ (3.82, 3.85)·10¹⁰` Pa;
* `wd_x`: the relativity parameter at `10⁹ kg/m³` is `∈ (0.800, 0.802)`;
* `chandrasekhar`: any `M > 0` whose square is the polytrope value has `M/M_sun ∈ (1.45, 1.46)`.
  The Lane–Emden numbers 2.01824 and 0.42422 are inputs, not derived here.

Experiment (one axiom):
* `r_siriusB` with `r_siriusB_bar`: radius of Sirius B, about 5634 km (Bond et al. 2017, quoted from
  memory). The bar `[5500, 5800]` km is **ours**, not the published uncertainty.
* `nonrel_outside_error_bar`: the non-relativistic polytrope with `M = 1.018` solar masses gives more than
  8700 km, so it is excluded.

Not checked here: the closed form with `arsinh`, the numerical mass–radius curve in the figure,
the Sommerfeld correction, and the neutron-star numbers.
-/

namespace WikiPhysics.DegeneracyPressure

noncomputable section

lemma lt_of_cube {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 3 < b ^ 3) : a < b := by
  by_contra hn
  push_neg at hn
  have := pow_le_pow_left₀ hb hn 3
  linarith

lemma lt_of_square {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 < b ^ 2) : a < b := by
  by_contra hn
  push_neg at hn
  have := pow_le_pow_left₀ hb hn 2
  linarith

/-! ## Six electrons in a box -/

theorem box_energy (E1 : ℝ) : 2 * (1 ^ 2 * E1 + 2 ^ 2 * E1 + 3 ^ 2 * E1) = 28 * E1 := by ring

theorem box_force (a L : ℝ) (hL : L ≠ 0) :
    HasDerivAt (fun s => a / s ^ 2) (-(2 * (a / L ^ 2) / L)) L := by
  have h1 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * L) L := by
    simpa using hasDerivAt_pow 2 L
  have h2 := (hasDerivAt_const L a).div h1 (pow_ne_zero 2 hL)
  refine h2.congr_deriv ?_
  first | (field_simp; ring) | field_simp

def E1 : ℝ := (6.62607015e-34) ^ 2 / (8 * 9.1093837e-31 * (1e-9) ^ 2)

theorem box_E1 : 0.376 < E1 / 1.602176634e-19 ∧ E1 / 1.602176634e-19 < 0.3761 := by
  unfold E1; constructor <;> norm_num

theorem box_force_num : 3.37e-9 < 56 * E1 / 1e-9 ∧ 56 * E1 / 1e-9 < 3.38e-9 := by
  unfold E1; constructor <;> norm_num

/-! ## The momentum integrals -/

theorem density_integral (hP pF : ℝ) :
    8 * Real.pi / hP ^ 3 * ∫ p in (0:ℝ)..pF, p ^ 2 = 8 * Real.pi * pF ^ 3 / (3 * hP ^ 3) := by
  rw [integral_pow]
  norm_num
  ring

theorem pressure_nonrel (hP m pF : ℝ) (hh : hP ≠ 0) (hm : m ≠ 0) :
    1 / 3 * (8 * Real.pi / hP ^ 3) * ((∫ p in (0:ℝ)..pF, p ^ 4) / m)
      = (8 * Real.pi * pF ^ 3 / (3 * hP ^ 3)) * pF ^ 2 / (5 * m) := by
  rw [integral_pow]
  norm_num
  first | (field_simp; ring) | field_simp

theorem pressure_rel (hP c0 pF : ℝ) (hh : hP ≠ 0) :
    1 / 3 * (8 * Real.pi / hP ^ 3) * (c0 * ∫ p in (0:ℝ)..pF, p ^ 3)
      = (8 * Real.pi * pF ^ 3 / (3 * hP ^ 3)) * pF * c0 / 4 := by
  rw [integral_pow]
  norm_num
  first | (field_simp; ring) | field_simp

/-- The energy of a uniform star, `A/R² - B/R`, is smallest at `R = 2A/B`. -/
theorem star_energy_min (A B R : ℝ) (hA : 0 < A) (hB : 0 < B) (hR : 0 < R) :
    A / (2 * A / B) ^ 2 - B / (2 * A / B) ≤ A / R ^ 2 - B / R := by
  have key : A / R ^ 2 - B / R - (A / (2 * A / B) ^ 2 - B / (2 * A / B))
      = (2 * A - B * R) ^ 2 / (4 * A * R ^ 2) := by
    have h1 := hA.ne'
    have h2 := hB.ne'
    have h3 := hR.ne'
    field_simp
    ring
  have hpos : 0 ≤ (2 * A - B * R) ^ 2 / (4 * A * R ^ 2) := by positivity
  linarith

/-! ## Copper -/

lemma pi_sq_bounds : 9.869 < Real.pi ^ 2 ∧ Real.pi ^ 2 < 9.870 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  constructor <;> nlinarith

theorem copper_kF (k : ℝ) (hk : 0 < k) (h : k ^ 3 = 3 * Real.pi ^ 2 * 8.49e28) :
    1.359e10 < k ∧ k < 1.360e10 := by
  obtain ⟨p1, p2⟩ := pi_sq_bounds
  constructor
  · apply lt_of_cube hk.le; rw [h]; norm_num; linarith
  · apply lt_of_cube (by norm_num); rw [h]; norm_num; linarith

/-- Fermi energy in joules, with `ħ = h/2π`, from the wave number. -/
def EF (k : ℝ) : ℝ := (6.62607015e-34) ^ 2 * k ^ 2 / (4 * Real.pi ^ 2 * (2 * 9.1093837e-31))

theorem copper_EF (k : ℝ) (hk : 0 < k) (h : k ^ 3 = 3 * Real.pi ^ 2 * 8.49e28) :
    7.03 * 1.602176634e-19 < EF k ∧ EF k < 7.06 * 1.602176634e-19 := by
  obtain ⟨p1, p2⟩ := pi_sq_bounds
  obtain ⟨k1, k2⟩ := copper_kF k hk h
  have s1 : (1.359e10 : ℝ) ^ 2 < k ^ 2 := pow_lt_pow_left₀ k1 (by norm_num) two_ne_zero
  have s2 : k ^ 2 < (1.360e10 : ℝ) ^ 2 := pow_lt_pow_left₀ k2 hk.le two_ne_zero
  have hd : 0 < 4 * Real.pi ^ 2 * (2 * 9.1093837e-31) := by positivity
  unfold EF
  constructor
  · rw [lt_div_iff₀ hd]
    norm_num at s1 ⊢
    linarith
  · rw [div_lt_iff₀ hd]
    norm_num at s2 ⊢
    linarith

theorem copper_P (k : ℝ) (hk : 0 < k) (h : k ^ 3 = 3 * Real.pi ^ 2 * 8.49e28) :
    3.82e10 < 2 / 5 * 8.49e28 * EF k ∧ 2 / 5 * 8.49e28 * EF k < 3.85e10 := by
  obtain ⟨e1, e2⟩ := copper_EF k hk h
  norm_num at e1 e2 ⊢
  constructor <;> linarith

/-! ## White dwarf matter at 10⁹ kg/m³ -/

/-- `x³ = 3π² n (ħ/mc)³ = 3 n h³/(8π (mc)³)`. -/
theorem wd_x (x : ℝ) (hx : 0 < x)
    (h : x ^ 3 * (8 * Real.pi * (9.1093837e-31 * 299792458) ^ 3)
      = 3 * (1e9 / (2 * 1.66053907e-27)) * (6.62607015e-34) ^ 3) :
    0.800 < x ∧ x < 0.802 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have hc : 0 < x ^ 3 := by positivity
  constructor
  · apply lt_of_cube hx.le
    by_contra hn
    push_neg at hn
    have : x ^ 3 * Real.pi ≤ (0.800:ℝ) ^ 3 * 3.1416 :=
      mul_le_mul hn h2.le Real.pi_pos.le (by norm_num)
    norm_num at h this
    linarith
  · apply lt_of_cube (by norm_num)
    by_contra hn
    push_neg at hn
    have : (0.802:ℝ) ^ 3 * 3.1415 ≤ x ^ 3 * Real.pi :=
      mul_le_mul hn h1.le (by norm_num) hc.le
    norm_num at h this
    linarith

/-! ## Chandrasekhar mass: `M² = (4π·2.01824)² (K'/(πG))³`, `K'³ = 3 h³c³/(512 π (2m_u)⁴)` -/

theorem chandrasekhar (M : ℝ) (hM : 0 < M)
    (h : M ^ 2 * (512 * Real.pi ^ 2 * (6.6743e-11) ^ 3 * (2 * 1.66053907e-27) ^ 4)
      = 16 * 2.01824 ^ 2 * 3 * (6.62607015e-34 * 299792458) ^ 3) :
    1.45 * 1.98841e30 < M ∧ M < 1.46 * 1.98841e30 := by
  obtain ⟨p1, p2⟩ := pi_sq_bounds
  have hc : 0 < M ^ 2 := by positivity
  constructor
  · apply lt_of_square hM.le
    by_contra hn
    push_neg at hn
    have : M ^ 2 * Real.pi ^ 2 ≤ (1.45 * 1.98841e30 : ℝ) ^ 2 * 9.870 :=
      mul_le_mul hn p2.le (by positivity) (by norm_num)
    norm_num at h this
    linarith
  · apply lt_of_square (by norm_num)
    by_contra hn
    push_neg at hn
    have : (1.46 * 1.98841e30 : ℝ) ^ 2 * 9.869 ≤ M ^ 2 * Real.pi ^ 2 :=
      mul_le_mul hn p1.le (by norm_num) hc.le
    norm_num at h this
    linarith

/-! ## Sirius B -/

/-- Radius of Sirius B, km. -/
axiom r_siriusB : ℝ
/-- Our bar around about 5634 km. -/
axiom r_siriusB_bar : (⟨5500, 5800⟩ : Bar).mem r_siriusB

/-- Non-relativistic polytrope: `R³ = K³/(0.42422³ G³ M)` with
`K³ = 9 h⁶/(64·125 π² m³ (2m_u)⁵)`, for `M = 1.018` solar masses. -/
theorem nonrel_radius (R0 : ℝ) (hR : 0 < R0)
    (h : R0 ^ 3 * (0.42422 ^ 3 * (6.6743e-11) ^ 3 * (1.018 * 1.98841e30)
        * (8000 * Real.pi ^ 2 * (9.1093837e-31) ^ 3 * (2 * 1.66053907e-27) ^ 5))
      = 9 * (6.62607015e-34) ^ 6) :
    8.7e6 < R0 := by
  obtain ⟨p1, p2⟩ := pi_sq_bounds
  apply lt_of_cube hR.le
  by_contra hn
  push_neg at hn
  have : R0 ^ 3 * Real.pi ^ 2 ≤ (8.7e6 : ℝ) ^ 3 * 9.870 :=
    mul_le_mul hn p2.le (by positivity) (by norm_num)
  norm_num at h this
  linarith

theorem nonrel_outside_error_bar (R0 : ℝ) (hR : 0 < R0)
    (h : R0 ^ 3 * (0.42422 ^ 3 * (6.6743e-11) ^ 3 * (1.018 * 1.98841e30)
        * (8000 * Real.pi ^ 2 * (9.1093837e-31) ^ 3 * (2 * 1.66053907e-27) ^ 5))
      = 9 * (6.62607015e-34) ^ 6) :
    r_siriusB < R0 / 1000 := by
  have h1 := nonrel_radius R0 hR h
  have h2 := r_siriusB_bar.2
  have h3 : (⟨5500, 5800⟩ : Bar).hi = 5800 := rfl
  rw [h3] at h2
  linarith

end

end WikiPhysics.DegeneracyPressure
