import WikiPhysics.Basic

/-!
# Young's modulus — מודול יאנג

* `wire_spring`: F = (EA/L) ΔL; `atomic_estimate`: a cubic lattice of springs κ at distance a has E = κ/a.
* `bulk_modulus`, `shear_modulus`: K = E/(3(1−2ν)), G = E/(2(1+ν)) from superposition of uniaxial stresses.
* `bending_inertia`: ∫ y² b dy over −h/2 … h/2 is b h³/12 (derivative check of the antiderivative and its values).
* `cantilever`: y = F(3Lx² − x³)/(6EI) has second derivative F(L − x)/(EI) and end value FL³/(3EI).
* `cubic_100`: E₁₀₀ = c₁₁ − 2c₁₂²/(c₁₁ + c₁₂) from free lateral contraction; numbers for wire, ruler, sound, rail, composite.

**Experimental axiom** (published): Young's modulus of polysilicon, 162 ± 14 GPa, average of 43 specimens (Sharpe, Turner, Edwards, Exp. Mech. 39 (1999) 162).
`voigt_within_error_bar`, `reuss_within_error_bar`: the upper and lower averages computed from the single-crystal constants
c₁₁ = 165.7, c₁₂ = 63.9, c₄₄ = 79.6 GPa both lie inside the bar. The crystal constants are standard values quoted from memory, without a bar.

**Not checked:** the table of materials (rounded textbook values), the entropy of rubber.
-/

namespace WikiPhysics.YoungsModulusMain

noncomputable section

theorem wire_spring (F A E L dL : ℝ) (hA : A ≠ 0) (hL : L ≠ 0) (h : F / A = E * (dL / L)) : F = E * A / L * dL := by
  rw [div_eq_iff hA] at h
  rw [h]; ring

/-- stress (force κ ε a per chain, one chain per a²) divided by strain -/
theorem atomic_estimate (k a eps : ℝ) (ha : a ≠ 0) (he : eps ≠ 0) : (k * (eps * a) / a ^ 2) / eps = k / a := by
  first | (field_simp; done) | (field_simp; ring1)

/-- strain under pressure P from three sides; volume strain is three times it -/
theorem bulk_modulus (P E nu : ℝ) (hP : P ≠ 0) (hE : E ≠ 0) (hn : 1 - 2 * nu ≠ 0) :
    P / (3 * (P / E - nu * P / E - nu * P / E)) = E / (3 * (1 - 2 * nu)) := by
  have h : P / E - nu * P / E - nu * P / E = P / E * (1 - 2 * nu) := by ring
  rw [h]
  first | (field_simp; done) | (field_simp; ring1)

theorem shear_modulus (t g E nu : ℝ) (ht : t ≠ 0) (hE : E ≠ 0) (hn : 1 + nu ≠ 0) (hg : g / 2 = t / E + nu * t / E) :
    t / g = E / (2 * (1 + nu)) := by
  have h : g = 2 * (t / E * (1 + nu)) := by linear_combination 2 * hg
  rw [h]
  first | (field_simp; done) | (field_simp; ring1)

theorem bending_inertia (b h : ℝ) : b * (h / 2) ^ 3 / 3 - b * (-(h / 2)) ^ 3 / 3 = b * h ^ 3 / 12 := by ring

theorem cantilever (F L k x : ℝ) :
    HasDerivAt (fun s => F * (3 * L * s ^ 2 - s ^ 3) / (6 * k)) (F * (6 * L * x - 3 * x ^ 2) / (6 * k)) x := by
  have h1 := (hasDerivAt_pow 2 x).const_mul (3 * L)
  have h2 := h1.sub (hasDerivAt_pow 3 x)
  have h3 := (h2.const_mul F).div_const (6 * k)
  convert h3 using 1
  push_cast
  ring

theorem cantilever_second (F L k x : ℝ) (hk : k ≠ 0) :
    HasDerivAt (fun s => F * (6 * L * s - 3 * s ^ 2) / (6 * k)) (F * (L - x) / k) x := by
  have h1 := (hasDerivAt_id' x).const_mul (6 * L)
  have h2 := h1.sub ((hasDerivAt_pow 2 x).const_mul 3)
  have h3 := (h2.const_mul F).div_const (6 * k)
  convert h3 using 1
  push_cast
  field_simp
  ring

theorem cantilever_end (F L k : ℝ) (hk : k ≠ 0) : F * (3 * L * L ^ 2 - L ^ 3) / (6 * k) = F * L ^ 3 / (3 * k) := by
  field_simp
  ring

/-- lateral stress zero: 0 = c₁₂ e₁ + (c₁₁ + c₁₂) e₂ -/
theorem cubic_100 (c11 c12 e1 e2 : ℝ) (h : c11 + c12 ≠ 0) (h0 : 0 = c12 * e1 + (c11 + c12) * e2) :
    c11 * e1 + 2 * c12 * e2 = (c11 - 2 * c12 ^ 2 / (c11 + c12)) * e1 := by
  have h2 : e2 = -(c12 * e1) / (c11 + c12) := by
    rw [eq_div_iff h]; linarith
  rw [h2]
  field_simp
  ring

theorem silicon_100 : |165.7 - 2 * 63.9 ^ 2 / (165.7 + 63.9) - (130.13 : ℝ)| < 0.01 := by
  rw [abs_lt]; constructor <;> norm_num

axiom E_poly : ℝ
/-- GPa, published standard deviation of the average over 43 specimens -/
axiom E_poly_bar : (pm 162 14).mem E_poly

def K : ℝ := (165.7 + 2 * 63.9) / 3
def G_voigt : ℝ := (165.7 - 63.9 + 3 * 79.6) / 5
def G_reuss : ℝ := 5 * (165.7 - 63.9) * 79.6 / (4 * 79.6 + 3 * (165.7 - 63.9))
def E_of (G : ℝ) : ℝ := 9 * K * G / (3 * K + G)

theorem voigt_within_error_bar : (pm 162 14).mem (E_of G_voigt) := by
  unfold E_of K G_voigt; constructor <;> norm_num

theorem reuss_within_error_bar : (pm 162 14).mem (E_of G_reuss) := by
  unfold E_of K G_reuss; constructor <;> norm_num

theorem averages : |E_of G_voigt - 165.86| < 0.01 ∧ |E_of G_reuss - 159.55| < 0.01 := by
  unfold E_of K G_voigt G_reuss
  constructor <;> (rw [abs_lt]; constructor <;> norm_num)

theorem ruler : (0.03 : ℝ) * 0.001 ^ 3 / 12 = 2.5e-12 ∧ (0.5 : ℝ) * 0.3 ^ 3 / (3 * 200e9 * 2.5e-12) = 0.009 := by
  constructor <;> norm_num

theorem sound_steel : (5047 : ℝ) ^ 2 < 200e9 / 7850 ∧ (200e9 : ℝ) / 7850 < 5048 ^ 2 := by constructor <;> norm_num

theorem rail : (200e9 : ℝ) * 1.2e-5 * 30 = 72e6 := by norm_num

theorem composite : (0.6 : ℝ) * 230 + 0.4 * 3 = 139.2 ∧ |1 / (0.6 / 230 + 0.4 / 3) - (7.356 : ℝ)| < 0.001 := by
  constructor
  · norm_num
  · rw [abs_lt]; constructor <;> norm_num

theorem measured_by_bending : |(0.5 : ℝ) * 0.027 / (3 * 2.5e-12 * 0.026) / 1e9 - 69.23| < 0.01 := by
  rw [abs_lt]; constructor <;> norm_num

end

end WikiPhysics.YoungsModulusMain
