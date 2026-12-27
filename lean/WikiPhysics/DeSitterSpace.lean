import WikiPhysics.Basic

/-!
# De Sitter space (מרחב דה סיטר)

**No experimental axiom.** The cosmological numbers use `H₀ = 67.4 km/s/Mpc` and `Ω_Λ = 0.685`
(Planck 2018 central values, from memory) as exact inputs; `H_Λ = H₀√Ω_Λ` is entered as the
rounded value `1.8078e-18 s⁻¹`.

Exact derivations:
* `static_patch_on_hyperboloid`: the static-patch embedding
  `X₀ = √(α²−r²) sinh(t/α)`, `X₁ = √(α²−r²) cosh(t/α)`, `|X⃗_⊥| = r` (r < α) satisfies
  `−X₀² + X₁² + r² = α²`;
* `flat_slicing_hubble`: `a(t) = e^{Ht}` has `ȧ = H a` and `ä = H² a`, so `ȧ/a = H` is constant
  and `ä/a = H² > 0` (accelerating);
* `friedmann_lambda`: `H² = Λ/3` (c = 1) is equivalent to `α = 1/H` with `Λ = 3/α²`, and the Ricci
  scalar `R = 4Λ = 12/α²` in four dimensions;
* `killing_count`: `n(n+1)/2 = 10` for n = 4.

Numbers:
* `lambda_value`: `Λ = 3H_Λ²/c²` lies in (1.090, 1.092)×10⁻⁵² m⁻²;
* `horizon_value`: `c/H_Λ` lies in (1.658, 1.659)×10²⁶ m;
* `gh_temperature`: `ħH_Λ/(2πk_B)` lies in (2.19, 2.21)×10⁻³⁰ K.
-/

namespace WikiPhysics.DeSitterSpace

noncomputable section

theorem static_patch_on_hyperboloid (α r t : ℝ) (hα : 0 < α) (hr : r ^ 2 ≤ α ^ 2) :
    -(Real.sqrt (α ^ 2 - r ^ 2) * Real.sinh (t / α)) ^ 2
      + (Real.sqrt (α ^ 2 - r ^ 2) * Real.cosh (t / α)) ^ 2 + r ^ 2 = α ^ 2 := by
  have hs : Real.sqrt (α ^ 2 - r ^ 2) ^ 2 = α ^ 2 - r ^ 2 := Real.sq_sqrt (by linarith)
  have hc := Real.cosh_sq_sub_sinh_sq (t / α)
  have e : -(Real.sqrt (α ^ 2 - r ^ 2) * Real.sinh (t / α)) ^ 2
      + (Real.sqrt (α ^ 2 - r ^ 2) * Real.cosh (t / α)) ^ 2
      = Real.sqrt (α ^ 2 - r ^ 2) ^ 2 * (Real.cosh (t / α) ^ 2 - Real.sinh (t / α) ^ 2) := by ring
  rw [e, hs, hc]; ring

theorem flat_slicing_hubble (H t : ℝ) :
    HasDerivAt (fun s => Real.exp (H * s)) (H * Real.exp (H * t)) t ∧
    HasDerivAt (fun s => H * Real.exp (H * s)) (H ^ 2 * Real.exp (H * t)) t := by
  have h1 : HasDerivAt (fun s => H * s) H t := by simpa using (hasDerivAt_id' t).const_mul H
  constructor
  · have h := h1.exp
    convert h using 1; ring
  · have h := (h1.exp).const_mul H
    convert h using 1; ring

theorem friedmann_lambda (α : ℝ) (hα : 0 < α) :
    (1 / α) ^ 2 = (3 / α ^ 2) / 3 ∧ 4 * (3 / α ^ 2) = 12 / α ^ 2 := by
  have h : α ≠ 0 := hα.ne'
  constructor
  · first | (field_simp; ring) | field_simp
  · ring

theorem killing_count : 4 * (4 + 1) / 2 = 10 := by norm_num

def HL : ℝ := 1.8078e-18
def cL : ℝ := 299792458

theorem lambda_value : (1.090e-52 : ℝ) < 3 * HL ^ 2 / cL ^ 2 ∧ 3 * HL ^ 2 / cL ^ 2 < 1.092e-52 := by
  unfold HL cL; norm_num

theorem horizon_value : (1.658e26 : ℝ) < cL / HL ∧ cL / HL < 1.659e26 := by
  unfold HL cL; norm_num

theorem gh_temperature : (2.19e-30 : ℝ) < 1.054571817e-34 * HL / (2 * Real.pi * 1.380649e-23) ∧
    1.054571817e-34 * HL / (2 * Real.pi * 1.380649e-23) < 2.21e-30 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hpos : (0 : ℝ) < 2 * Real.pi * 1.380649e-23 := by positivity
  unfold HL
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

end

end WikiPhysics.DeSitterSpace
