import WikiPhysics.Basic

/-!
# Lattice gauge theory (תורת כיול על סריג)

Exact statements:
* `plaquette_gauge`: in any group the product around a plaquette changes only by conjugation;
* `even_count`, `odd_count`: of the 16 states of a Z₂ plaquette, 8 have product +1 and 8 have −1;
* `plaquette_mean`: hence `⟨P⟩ = tanh β`; `link_mean`: a link and its gauge partner cancel;
* `one_minus_cos`: `1 − cos θ ≤ θ²/2` (the continuum form of the Wilson action);
* `double_plaquette`: a shared link drops out of the 1×2 loop.
Numbers: tanh 1, tanh ½, the heat-bath example, `33 ln 2 / 4π² = 0.58`.

Data (axiom): `sig3`, the string tension of the three-dimensional Z₂ theory at β = 0.73107, `0.0440 ± 0.0003`
(Caselle, Hasenbusch, Panero, hep-lat/0211012, table 2; a Monte Carlo result with its published error).
`two_dimensional_law_outside_error_bar`: the two-dimensional formula `exp(−σ) = tanh β` fails for it.

Not checked: duality, the value of the critical point, Elitzur's theorem for an infinite lattice, asymptotic freedom,
fermion doubling.
-/

namespace WikiPhysics.LatticeGaugeTheory

noncomputable section

open Real

theorem plaquette_gauge {G : Type*} [Group G] (g₁ g₂ g₃ g₄ a b c d : G) :
    (g₁ * a * g₂⁻¹) * (g₂ * b * g₃⁻¹) * (g₃ * c * g₄⁻¹) * (g₄ * d * g₁⁻¹) = g₁ * (a * b * c * d) * g₁⁻¹ := by
  group

theorem even_count : ((Finset.univ : Finset (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2)).filter
    (fun p => p.1 + p.2.1 + p.2.2.1 + p.2.2.2 = 0)).card = 8 := by decide

theorem odd_count : ((Finset.univ : Finset (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2)).filter
    (fun p => p.1 + p.2.1 + p.2.2.1 + p.2.2.2 = 1)).card = 8 := by decide

theorem plaquette_mean (β : ℝ) :
    (8 * exp β - 8 * exp (-β)) / (8 * exp β + 8 * exp (-β)) = tanh β := by
  have h : (0 : ℝ) < exp β + exp (-β) := by positivity
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  field_simp

theorem link_mean (u w : ℝ) : u * w + (-u) * w = 0 := by ring

theorem double_plaquette (a b c s d e f : ℝ) (hs : s ^ 2 = 1) :
    (a * b * c * s) * (s * d * e * f) = a * b * c * d * e * f := by
  calc (a * b * c * s) * (s * d * e * f) = s ^ 2 * (a * b * c * d * e * f) := by ring
    _ = _ := by rw [hs]; ring

theorem one_minus_cos (θ : ℝ) : 1 - cos θ ≤ θ ^ 2 / 2 := by
  have := Real.one_sub_sq_div_two_le_cos (x := θ)
  linarith

/-- `tanh ½ = (e − 1)/(e + 1)` -/
theorem tanh_half : (0.462 : ℝ) < (exp 1 - 1) / (exp 1 + 1) ∧ (exp 1 - 1) / (exp 1 + 1) < (0.4622 : ℝ) := by
  have a := Real.exp_one_gt_d9
  have b := Real.exp_one_lt_d9
  have h : (0 : ℝ) < exp 1 + 1 := by linarith
  constructor
  · rw [lt_div_iff₀ h]; linarith
  · rw [div_lt_iff₀ h]; linarith

/-- heat bath: `e/(e + 1/e) = e²/(e² + 1)` -/
theorem heat_bath : (0.880 : ℝ) < exp 1 ^ 2 / (exp 1 ^ 2 + 1) ∧ exp 1 ^ 2 / (exp 1 ^ 2 + 1) < (0.881 : ℝ) := by
  have a := Real.exp_one_gt_d9
  have b := Real.exp_one_lt_d9
  have s1 : (7.389 : ℝ) < exp 1 ^ 2 := by nlinarith
  have s2 : exp 1 ^ 2 < (7.390 : ℝ) := by nlinarith
  have h : (0 : ℝ) < exp 1 ^ 2 + 1 := by linarith
  constructor
  · rw [lt_div_iff₀ h]; linarith
  · rw [div_lt_iff₀ h]; linarith

theorem halving : (0.57 : ℝ) < 33 * log 2 / (4 * π ^ 2) ∧ 33 * log 2 / (4 * π ^ 2) < (0.59 : ℝ) := by
  have a := Real.log_two_gt_d9
  have b := Real.log_two_lt_d9
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have s1 : (9.869 : ℝ) < π ^ 2 := by nlinarith
  have s2 : π ^ 2 < (9.870 : ℝ) := by nlinarith
  have h : (0 : ℝ) < 4 * π ^ 2 := by linarith
  constructor
  · rw [lt_div_iff₀ h]; linarith
  · rw [div_lt_iff₀ h]; linarith

/-! ## Three dimensions -/

axiom sig3 : ℝ
axiom sig3_bar : (pm 0.0440 0.0003).mem sig3

theorem two_dimensional_law_outside_error_bar : tanh 0.73107 < exp (-sig3) := by
  have h1 : sig3 ≤ (0.0440 : ℝ) + 0.0003 := sig3_bar.2
  have h2 : -sig3 + 1 ≤ exp (-sig3) := Real.add_one_le_exp _
  have b := Real.exp_one_lt_d9
  have a := Real.exp_one_gt_d9
  have e1 : exp (0.73107 : ℝ) < exp 1 := Real.exp_lt_exp.mpr (by norm_num)
  have e0 : (1 : ℝ) < exp 0.73107 := Real.one_lt_exp_iff.mpr (by norm_num)
  have en : exp (-(0.73107 : ℝ)) = (exp 0.73107)⁻¹ := Real.exp_neg _
  have pos : (0 : ℝ) < exp 0.73107 := by linarith
  have key : tanh (0.73107 : ℝ) < 0.9 := by
    rw [Real.tanh_eq_sinh_div_cosh, div_lt_iff₀ (Real.cosh_pos _), Real.sinh_eq, Real.cosh_eq, en]
    have inv : (0.36 : ℝ) < (exp 0.73107)⁻¹ := by
      rw [lt_inv_comm₀ (by norm_num) pos]
      have : (2.7182818286 : ℝ) < (0.36 : ℝ)⁻¹ := by norm_num
      linarith
    linarith
  linarith

end

end WikiPhysics.LatticeGaugeTheory
