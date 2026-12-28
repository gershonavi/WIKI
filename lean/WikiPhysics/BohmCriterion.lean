import WikiPhysics.Basic

/-!
# Bohm criterion (קריטריון בוהם)

Dimensionless sheath: potential drop `χ ≥ 0`, Mach number `M` of the entering ions,
`n_i = 1/√(1+2χ/M²)`, `n_e = e^{−χ}`.

* **Sufficient**: `M ≥ 1` gives `n_i ≥ n_e` for every `χ ≥ 0` (`ions_exceed`).
* **Necessary**: for `0 < M < 1` there is a drop `χ > 0` where the electrons are in excess (`slow_ions_fail`).
* The linearised equation, exponential against oscillating solutions.
* Presheath drop, Bohm current, floating potential (as `e^{2χ} = M/2πm`), Child-law sheath thickness.

**No experimental axiom**: the plasma parameters are an example and no measured quantity is predicted.
Cold collisionless ions and Boltzmann electrons are assumptions of the model.
* `sheath_integral`: the derivative of M²(√(1+2χ/M²) − 1) + e^{−χ} − 1 is n_i − n_e; `wall_field`, `heat_flux` (worked numbers).
-/

namespace WikiPhysics.BohmCriterion

open Real

noncomputable section

/-- squared inverse densities: ions `1 + 2χ/M²`, electrons `e^{2χ}` -/
theorem inverse_sq (M χ : ℝ) (hM : 1 ≤ M) (hχ : 0 ≤ χ) : 1 + 2 * χ / M ^ 2 ≤ Real.exp (2 * χ) := by
  have h1 : (1 : ℝ) ≤ M ^ 2 := one_le_pow₀ hM
  have h2 : 2 * χ / M ^ 2 ≤ 2 * χ := div_le_self (by linarith) h1
  have h3 := Real.add_one_le_exp (2 * χ)
  linarith

def ni (M χ : ℝ) : ℝ := 1 / √(1 + 2 * χ / M ^ 2)
def ne (χ : ℝ) : ℝ := Real.exp (-χ)
theorem ions_exceed (M χ : ℝ) (hM : 1 ≤ M) (hχ : 0 ≤ χ) : ne χ ≤ ni M χ := by
  have hp : 0 < 1 + 2 * χ / M ^ 2 := by positivity
  have h := inverse_sq M χ hM hχ
  have hs : √(1 + 2 * χ / M ^ 2) ≤ Real.exp χ := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨(Real.exp_pos χ).le, ?_⟩
    have e : Real.exp χ ^ 2 = Real.exp (2 * χ) := by rw [sq, ← Real.exp_add]; ring_nf
    rw [e]; exact h
  unfold ne ni
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hp) hs

/-- subsonic ions: with `a = 1/M² > 1`, at `χ = (a−1)/(4a)` one has `e^{2χ} < 1 + 2aχ` -/
theorem slow_ions_fail (a : ℝ) (ha : 1 < a) :
    0 < (a - 1) / (4 * a) ∧ Real.exp (2 * ((a - 1) / (4 * a))) < 1 + 2 * a * ((a - 1) / (4 * a)) := by
  have hp : 0 < a := by linarith
  have h0 : 0 < (a - 1) / (4 * a) := div_pos (by linarith) (by linarith)
  refine ⟨h0, ?_⟩
  set y := 2 * ((a - 1) / (4 * a)) with hy
  have y0 : 0 < y := by linarith
  have e1 : y * (2 * a) = a - 1 := by rw [hy]; field_simp; ring
  have y1 : y < 1 / 2 := by nlinarith
  -- e^y ≤ 1/(1−y), and 1/(1−y) < 1 + a y
  have h1 : Real.exp y * (1 - y) ≤ 1 := by
    have h3 := Real.add_one_le_exp (-y)
    have h4 : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos y]
  have h2 : 1 < (1 + a * y) * (1 - y) := by nlinarith [mul_pos y0 y0, mul_pos hp y0]
  have h5 : Real.exp y < 1 + a * y := by
    by_contra hc
    push_neg at hc
    have : (1 + a * y) * (1 - y) ≤ Real.exp y * (1 - y) := mul_le_mul_of_nonneg_right hc (by linarith)
    linarith
  have e2 : 1 + 2 * a * ((a - 1) / (4 * a)) = 1 + a * y := by rw [hy]; ring
  rw [e2]; exact h5

/-- worked numbers at `χ = 0.1`, squared: `1/1.2` ions at `M = 1`, `1/1.8` at `M = 1/2` -/
theorem example_ions : |(0.9129 : ℝ) ^ 2 - 1 / 1.2| < 0.0001 ∧ |(0.7454 : ℝ) ^ 2 - 1 / 1.8| < 0.0001 := by
  constructor <;> rw [abs_lt] <;> constructor <;> norm_num
theorem slow_example : 1 + 2 * (0.1 : ℝ) / 0.5 ^ 2 = 1.8 := by norm_num

/-! ## Linearised equation -/

theorem linear (χ M : ℝ) (hM : M ≠ 0) : (1 - χ / M ^ 2) - (1 - χ) = (1 - 1 / M ^ 2) * χ := by
  field_simp; ring
theorem growing (k x : ℝ) : HasDerivAt (fun s => k * Real.exp (k * s)) (k ^ 2 * Real.exp (k * x)) x := by
  have h1 : HasDerivAt (fun s : ℝ => k * s) k x := by simpa using (hasDerivAt_id x).const_mul k
  have h := h1.exp.const_mul k
  convert h using 1
  ring
/-- `sin` solves the equation with negative coefficient -/
theorem oscillating (k x : ℝ) : HasDerivAt (fun s => k * Real.cos (k * s)) (-(k ^ 2) * Real.sin (k * x)) x := by
  have h1 : HasDerivAt (fun s : ℝ => k * s) k x := by simpa using (hasDerivAt_id x).const_mul k
  have h := h1.cos.const_mul k
  convert h using 1
  ring

/-! ## Argon, 3 eV, 10¹⁶ m⁻³ -/

def Mar : ℝ := 39.948 * 1.66054e-27
/-- the square of the ion sound speed -/
def cs2 : ℝ := 3 * 1.602177e-19 / Mar
theorem sound_speed : 2691 ^ 2 < cs2 ∧ cs2 < 2692 ^ 2 := by unfold cs2 Mar; constructor <;> norm_num
theorem presheath (M T u : ℝ) (hM : M ≠ 0) (h : u ^ 2 = T / M) : 1 / 2 * M * u ^ 2 = T / 2 := by
  rw [h]; field_simp
theorem edge_density : 0.606 < Real.exp (-(1 / 2)) ∧ Real.exp (-(1 / 2)) < 0.607 := by
  have e : Real.exp (-(1 / 2)) ^ 2 * Real.exp 1 = 1 := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]; norm_num
  have h1 := Real.exp_one_gt_d9; have h2 := Real.exp_one_lt_d9
  have hp := Real.exp_pos (-(1 / 2) : ℝ)
  norm_num at h1 h2
  constructor
  · by_contra hc
    push_neg at hc
    have : Real.exp (-(1 / 2)) ^ 2 ≤ 0.606 ^ 2 := pow_le_pow_left₀ hp.le hc 2
    nlinarith [Real.exp_pos (1 : ℝ)]
  · by_contra hc
    push_neg at hc
    have : (0.607 : ℝ) ^ 2 ≤ Real.exp (-(1 / 2)) ^ 2 := pow_le_pow_left₀ (by norm_num) hc 2
    nlinarith [Real.exp_pos (1 : ℝ)]
theorem bohm_current : |0.6065 * 1.602177e-19 * 1e16 * (2692 : ℝ) - 2.6| < 0.02 := by
  rw [abs_lt]; constructor <;> norm_num

/-- floating wall: equal fluxes give `e^{2χ} = M/(2πm)` -/
theorem floating (M m T x : ℝ) (hM : 0 < M) (hm : 0 < m) (hT : 0 < T)
    (h : (Real.exp (-x)) ^ 2 * (T / (2 * π * m)) = T / M) : Real.exp (2 * x) = M / (2 * π * m) := by
  have hp := Real.pi_pos
  have e : Real.exp (2 * x) * (Real.exp (-x)) ^ 2 = 1 := by
    rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_zero]; ring_nf
  have h2 : (Real.exp (-x)) ^ 2 = 2 * π * m / M := by
    field_simp at h ⊢
    linarith
  rw [h2] at e
  field_simp at e ⊢
  linarith
theorem argon_ratio : 11580 < Mar / (2 * π * 9.10938e-31) ∧ Mar / (2 * π * 9.10938e-31) < 11600 := by
  have h1 := Real.pi_gt_d4; have h2 := Real.pi_lt_d4
  norm_num at h1 h2
  have hp := Real.pi_pos
  unfold Mar
  constructor
  · rw [lt_div_iff₀ (by positivity)]; norm_num; linarith
  · rw [div_lt_iff₀ (by positivity)]; norm_num; linarith

/-- Child sheath, in Debye lengths, for `2eV/T = 200/3`: `s⁴ = (4/81)(200/3)³`, `s ≈ 11` -/
theorem child_thickness (s : ℝ) (hs : 0 < s) (h : s ^ 4 = 4 / 81 * (200 / 3) ^ 3) : 10.9 < s ∧ s < 11.1 := by
  constructor
  · exact lt_of_pow_lt_pow_left₀ 4 hs.le (by rw [h]; norm_num)
  · exact lt_of_pow_lt_pow_left₀ 4 (by norm_num) (by rw [h]; norm_num)

theorem sheath_integral (M x : ℝ) (hM : M ≠ 0) (hx : 0 < 1 + 2 * x / M ^ 2) :
    HasDerivAt (fun s => M ^ 2 * (Real.sqrt (1 + 2 * s / M ^ 2) - 1) + (Real.exp (-s) - 1))
      (1 / Real.sqrt (1 + 2 * x / M ^ 2) - Real.exp (-x)) x := by
  have h0 : HasDerivAt (fun s : ℝ => 1 + 2 * s / M ^ 2) (2 / M ^ 2) x := by
    have h := (((hasDerivAt_id x).const_mul 2).div_const (M ^ 2)).const_add 1
    simpa using h
  have h1 := ((h0.sqrt hx.ne').sub_const 1).const_mul (M ^ 2)
  have h2 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-x)) x := by
    have h := (hasDerivAt_neg x).exp
    simpa using h
  have h3 := h1.add (h2.sub_const 1)
  refine h3.congr_deriv ?_
  have hs : Real.sqrt (1 + 2 * x / M ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  have e : M ^ 2 * (2 / M ^ 2 / (2 * Real.sqrt (1 + 2 * x / M ^ 2))) = 1 / Real.sqrt (1 + 2 * x / M ^ 2) := by
    first | (field_simp; done) | (field_simp; ring)
  rw [e]; ring
theorem wall_field : (3.224 : ℝ) ^ 2 < 1 + 2 * 4.7 ∧ (1 + 2 * 4.7 : ℝ) < 3.226 ^ 2 ∧
    |(1.57 * (3 / 1.29e-4) : ℝ) - 3.65e4| < 0.02e4 := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num
  · norm_num
  · rw [abs_lt]; constructor <;> norm_num
theorem heat_flux : |(7.2 * 6.1e15 * 2690 * (3 * 1.602e-19) : ℝ) - 57| < 1 ∧
    |(7 * 5e18 * 8.8e4 * (100 * 1.602e-19) / 1e6 : ℝ) - 49| < 1 := by
  constructor <;> (rw [abs_lt]; constructor <;> norm_num)

end

end WikiPhysics.BohmCriterion
