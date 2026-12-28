import Mathlib

/-!
# Supergravity — על-כבידה

* `graviton_states`: (D-2)(D-1)/2 - 1 = D(D-3)/2; the values 2 (D = 4) and 44 (D = 11).
* `eleven_dimensions`: 44 + C(9,3) = 128 = 8·16.
* `n8_total`, `n8_bosons`, `n8_fermions`: 256 = 128 + 128 from the binomials C(8,k);
  `helicity_steps`: from 2 to -2 there are eight half steps.
* `spinor_bound`: 8·4 = 32 and 64/4 = 16 > 8.
* `polonyi_*`: at φ = √3 - 1 with β = 2 - √3 the superpotential is m, its covariant derivative √3 m ≠ 0,
  the potential vanishes, and so does its derivative (`HasDerivAt`); `polonyi_exponent`: φ²/2 = 2 - √3.
* `gravitino_scale`: 10²²/(√3·2.435·10¹⁸) lies between 2370 and 2372.
* `anomaly_dimension`: 32·31/2 = 2·248 = 496.

No experimental axiom: no superpartner has been observed, so there is no measured value to compare with.
Not proved: the supersymmetry algebra, Nahm's theorem, anomaly cancellation. The counting rules and the
sizes of the spinors (32 in D = 11, 64 in D = 12) are inputs.
* `susy_square`: (pσ + wτ)² = p² + w² + στ[p, w] in any ring where σ, τ commute with p, w, anticommute and square to one;
* `four_dimensions`, `reduction` (44 = 2 + 14 + 28, 84 = 42 + 35 + 7, 28 vectors, 70 scalars); `extremal`, `horizons`.
-/

namespace WikiPhysics.SupergravityCounting

noncomputable section

open Real

theorem graviton_states (D : ℝ) : (D - 2) * (D - 1) / 2 - 1 = D * (D - 3) / 2 := by ring

theorem graviton_values : 4 * (4 - 3) / 2 = 2 ∧ 11 * (11 - 3) / 2 = 44 := by
  constructor <;> norm_num

theorem eleven_dimensions : 44 + Nat.choose 9 3 = 128 ∧ (11 - 3) * (32 / 2) = 128 := by
  constructor <;> decide

theorem n8_total : ∑ k ∈ Finset.range 9, Nat.choose 8 k = 256 := by decide

theorem n8_bosons : Nat.choose 8 0 + Nat.choose 8 2 + Nat.choose 8 4 + Nat.choose 8 6 +
    Nat.choose 8 8 = 128 := by decide

theorem n8_fermions : Nat.choose 8 1 + Nat.choose 8 3 + Nat.choose 8 5 + Nat.choose 8 7 = 128 := by
  decide

theorem helicity_steps : ((2 : ℝ) - (-2)) / (1 / 2) = 8 := by norm_num

theorem spinor_bound : 8 * 4 = 32 ∧ 64 / 4 = 16 ∧ 8 < 16 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

def beta : ℝ := 2 - Real.sqrt 3
def phi0 : ℝ := Real.sqrt 3 - 1

def W (m x : ℝ) : ℝ := m * (x + beta)
/-- covariant derivative W' + φ W, with W' = m -/
def DW (m x : ℝ) : ℝ := m + x * W m x

def V (m x : ℝ) : ℝ := Real.exp (x ^ 2) * (DW m x ^ 2 - 3 * W m x ^ 2)

theorem sq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

theorem polonyi_W (m : ℝ) : W m phi0 = m := by unfold W phi0 beta; ring

theorem polonyi_DW (m : ℝ) : DW m phi0 = Real.sqrt 3 * m := by
  unfold DW; rw [polonyi_W]; unfold phi0; ring

theorem polonyi_broken (m : ℝ) (hm : m ≠ 0) : DW m phi0 ≠ 0 := by
  rw [polonyi_DW]
  have h : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  exact mul_ne_zero h hm

theorem polonyi_vacuum (m : ℝ) : V m phi0 = 0 := by
  unfold V
  rw [polonyi_DW, polonyi_W, mul_pow, sq3]
  ring

/-- the bracket of the potential, for m = 1 -/
def br (x : ℝ) : ℝ := (1 + x * (x + beta)) ^ 2 - 3 * (x + beta) ^ 2

theorem br_deriv (x : ℝ) :
    HasDerivAt br (2 * (1 + x * (x + beta)) * (2 * x + beta) - 6 * (x + beta)) x := by
  have h0 := hasDerivAt_id x
  have h1 : HasDerivAt (fun y : ℝ => y + beta) 1 x := by simpa using h0.add_const beta
  have h2 : HasDerivAt (fun y : ℝ => 1 + y * (y + beta)) (1 * (x + beta) + x * 1) x := by
    simpa using (h0.mul h1).const_add 1
  have h3 := (h2.pow 2).sub ((h1.pow 2).const_mul 3)
  unfold br
  convert h3 using 1
  simp
  ring

theorem polonyi_stationary : HasDerivAt br 0 phi0 := by
  have h := br_deriv phi0
  have e : 2 * (1 + phi0 * (phi0 + beta)) * (2 * phi0 + beta) - 6 * (phi0 + beta) = 0 := by
    have s := sq3
    unfold phi0 beta
    linear_combination 2 * s
  rwa [e] at h

theorem polonyi_exponent : phi0 ^ 2 / 2 = 2 - Real.sqrt 3 := by
  have s := sq3
  unfold phi0
  linear_combination s / 2

theorem gravitino_scale : (2370 : ℝ) < 1e22 / (Real.sqrt 3 * 2.435e18) ∧
    1e22 / (Real.sqrt 3 * 2.435e18) < (2372 : ℝ) := by
  have l : (1.73205 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have u : Real.sqrt 3 < (1.73206 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have p : 0 < Real.sqrt 3 * 2.435e18 := by positivity
  constructor
  · rw [lt_div_iff₀ p]; linarith
  · rw [div_lt_iff₀ p]; linarith

theorem anomaly_dimension : 32 * 31 / 2 = 496 ∧ 2 * 248 = 496 := by constructor <;> norm_num

theorem susy_square {A : Type*} [Ring A] (p w s t : A) (hs : s * s = 1) (ht : t * t = 1) (hst : t * s = -(s * t))
    (h1 : p * s = s * p) (h2 : w * s = s * w) (h3 : p * t = t * p) (h4 : w * t = t * w) :
    (p * s + w * t) * (p * s + w * t) = p * p + w * w + s * t * (p * w - w * p) := by
  have a1 : p * s * (p * s) = p * p := by
    rw [h1, mul_assoc, ← mul_assoc p s p, h1, mul_assoc s p p, ← mul_assoc s s, hs, one_mul]
  have a2 : w * t * (w * t) = w * w := by
    rw [h4, mul_assoc, ← mul_assoc w t w, h4, mul_assoc t w w, ← mul_assoc t t, ht, one_mul]
  have a3 : p * s * (w * t) = s * t * (p * w) := by
    rw [h1, h4, mul_assoc, ← mul_assoc p t w, h3, mul_assoc t p w, ← mul_assoc]
  have a4 : w * t * (p * s) = -(s * t * (w * p)) := by
    rw [h4, h1, mul_assoc, ← mul_assoc w s p, h2, mul_assoc s w p, ← mul_assoc, hst, neg_mul]
  rw [add_mul, mul_add, mul_add, a1, a2, a3, a4, mul_sub]
  abel
theorem four_dimensions : 4 * (4 - 3) / 2 = 2 ∧ (4 - 3) * (4 / 2) = 2 := by constructor <;> norm_num
theorem reduction : 2 + 7 * 2 + 7 * 8 / 2 = 44 ∧ Nat.choose 7 2 * 2 + Nat.choose 7 3 + 7 = 84 ∧ 7 + Nat.choose 7 2 = 28 ∧
    7 * 8 / 2 + Nat.choose 7 3 + 7 = 70 := by decide
theorem extremal (M r : ℝ) (hr : r ≠ 0) : 1 - 2 * M / r + M ^ 2 / r ^ 2 = (1 - M / r) ^ 2 := by
  field_simp <;> ring
theorem horizons (M Q d : ℝ) (h : d ^ 2 = M ^ 2 - Q ^ 2) : (M + d) ^ 2 - 2 * M * (M + d) + Q ^ 2 = 0 := by
  linear_combination h

end

end WikiPhysics.SupergravityCounting
