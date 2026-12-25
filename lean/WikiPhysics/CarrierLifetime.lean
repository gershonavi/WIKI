import WikiPhysics.Basic

/-!
# Carrier lifetime (זמן החיים של נושאי מטען)

**No experimental axiom.** The article's numbers (lifetimes from typical capture cross
sections, recombination coefficients and doping levels) are illustrative evaluations with
literature-typical inputs, not comparisons with one measurement with a published error bar.

Exact checks of the derivations:
* `decay_solves`: `Δn(t) = Δn₀ e^{−t/τ}` solves `dΔn/dt = −Δn/τ`;
* `one_lifetime_fraction`: after one lifetime the recombined fraction `1 − e^{−1}` lies in
  (0.63212, 0.63213);
* `diffusion_profile`: `e^{−x/L}` solves `D Δn'' = Δn/τ` exactly when `L² = Dτ`
  (algebraic form `D (1/L)² = 1/τ`);
* `srh_rate`: with the steady-state trap occupancy
  `f = (cₙn + c_p p₁)/(cₙ(n+n₁) + c_p(p+p₁))`, the electron capture rate
  `cₙ[(1−f)n − f n₁]` equals `cₙc_p(np − n₁p₁)/(cₙ(n+n₁) + c_p(p+p₁))`
  (Shockley–Read–Hall), and `srh_balance`: it also equals the hole capture rate;
* `ocvd_slope`: if `V(t) = a ln(c e^{−t/τ})` then `dV/dt = −a/τ` (open-circuit voltage decay);
* numbers: `D = 1350·0.025852 ∈ (34.90, 34.91)` cm²/s, `L = √(Dτ) ∈ (0.186, 0.188)` cm for
  `τ = 1 ms`; effective lifetime of 1, 2 and 21 ms in parallel `∈ (0.646, 0.647)` ms.
-/

namespace WikiPhysics.CarrierLifetime

theorem decay_solves (n0 τ t : ℝ) (hτ : τ ≠ 0) :
    HasDerivAt (fun s => n0 * Real.exp (-s / τ)) (-(n0 * Real.exp (-t / τ)) / τ) t := by
  have h1 : HasDerivAt (fun s : ℝ => -s / τ) (-1 / τ) t := by
    have := (hasDerivAt_id' t).neg.div_const τ
    simpa using this
  have h2 := (h1.exp).const_mul n0
  convert h2 using 1
  field_simp

theorem one_lifetime_fraction : (0.63212:ℝ) < 1 - Real.exp (-1) ∧ 1 - Real.exp (-1) < 0.63213 := by
  have e1 := Real.exp_one_gt_d9
  have e2 := Real.exp_one_lt_d9
  have hm : Real.exp (-1) = 1 / Real.exp 1 := by rw [Real.exp_neg]; ring
  have hp : 0 < Real.exp 1 := Real.exp_pos 1
  rw [hm]
  constructor
  · have : 1 / Real.exp 1 < 0.36788 := by rw [div_lt_iff₀ hp]; nlinarith
    linarith
  · have : (0.36787:ℝ) < 1 / Real.exp 1 := by rw [lt_div_iff₀ hp]; nlinarith
    linarith

theorem diffusion_profile (D τ L : ℝ) (hτ : τ ≠ 0) (hL : L ≠ 0) (h : L ^ 2 = D * τ) :
    D * (1 / L) ^ 2 = 1 / τ := by
  have hD : D = L ^ 2 / τ := by field_simp; linarith
  rw [hD]; field_simp

theorem srh_rate (cn cp n p n1 p1 : ℝ) (hden : cn * (n + n1) + cp * (p + p1) ≠ 0) :
    cn * ((1 - (cn * n + cp * p1) / (cn * (n + n1) + cp * (p + p1))) * n
        - (cn * n + cp * p1) / (cn * (n + n1) + cp * (p + p1)) * n1)
      = cn * cp * (n * p - n1 * p1) / (cn * (n + n1) + cp * (p + p1)) := by
  field_simp
  ring

theorem srh_balance (cn cp n p n1 p1 : ℝ) (hden : cn * (n + n1) + cp * (p + p1) ≠ 0) :
    cp * ((cn * n + cp * p1) / (cn * (n + n1) + cp * (p + p1)) * p
        - (1 - (cn * n + cp * p1) / (cn * (n + n1) + cp * (p + p1))) * p1)
      = cn * cp * (n * p - n1 * p1) / (cn * (n + n1) + cp * (p + p1)) := by
  field_simp
  ring

theorem ocvd_slope (a c τ t : ℝ) (hc : 0 < c) (hτ : τ ≠ 0) :
    HasDerivAt (fun s => a * Real.log (c * Real.exp (-s / τ))) (-a / τ) t := by
  have heq : (fun s => a * Real.log (c * Real.exp (-s / τ))) = fun s => a * (Real.log c - s / τ) := by
    funext s
    rw [Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  rw [heq]
  have h1 : HasDerivAt (fun s : ℝ => Real.log c - s / τ) (-(1 / τ)) t := by
    have := ((hasDerivAt_id' t).div_const τ).const_sub (Real.log c)
    simpa using this
  convert h1.const_mul a using 1
  field_simp

theorem einstein_D : (34.90:ℝ) < 1350 * 0.025852 ∧ 1350 * (0.025852:ℝ) < 34.91 := by
  constructor <;> norm_num

theorem diffusion_length :
    (0.186:ℝ) < Real.sqrt (34.9 * 1e-3) ∧ Real.sqrt (34.9 * 1e-3) < 0.188 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem effective_lifetime :
    (0.646e-3:ℝ) < 1 / (1 / 1e-3 + 1 / 2e-3 + 1 / 21e-3) ∧
      1 / (1 / (1e-3:ℝ) + 1 / 2e-3 + 1 / 21e-3) < 0.647e-3 := by
  constructor <;> norm_num

end WikiPhysics.CarrierLifetime
