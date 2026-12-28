import WikiPhysics.Basic

/-!
# Phosphors (זרחן, חומר)

* `stokes_shift`: for two equal parabolas displaced by Q₀ the vertical absorption and emission energies differ by K Q₀²;
* `crossing`: the barrier `E_em²/(2Δ)`; `bimolecular`: the decay law of meeting electrons and holes;
* `quantum_deficit`: one photon out per photon in gives at most the energy ratio λ_abs/λ_em;
* `white_led`, `lamp`, `cathode`, `spacing`: worked numbers.

Data: lifetimes of 1 % Ce in YAG, 94 ns (low temperature), 63 ns (600 K), 9 ns (860 K)
(J. Mater. Chem. C 2018, c8tc02907e), used without an error. Axiom: the activation energy `Ea` lies between the two
published fits, 0.45 and 0.53 eV. `barrier_within_error_bar`: any energy that satisfies the single-barrier relation
between the two temperatures lies in that range (more sharply between 0.478 and 0.513 eV).

Not checked: the single-barrier model itself, the factor 2.9 per electron-hole pair (from memory).
-/

namespace WikiPhysics.PhosphorMaterial

noncomputable section

open Real

theorem stokes_shift (E0 K Q0 : ℝ) :
    ((E0 + 1 / 2 * K * (0 - Q0) ^ 2) - 1 / 2 * K * 0 ^ 2) - (E0 + 1 / 2 * K * (Q0 - Q0) ^ 2 - 1 / 2 * K * Q0 ^ 2)
      = K * Q0 ^ 2 := by ring

theorem stokes_positive (K Q0 : ℝ) (hK : 0 < K) (hQ : Q0 ≠ 0) : 0 < K * Q0 ^ 2 := by positivity

/-- height of the crossing point of the parabolas above the excited minimum: `E_em²/(2Δ)` with `Δ = K Q₀²` -/
theorem crossing (E0 K Q0 Q : ℝ) (hK : K ≠ 0) (hQ : Q0 ≠ 0)
    (h : 1 / 2 * K * Q ^ 2 = E0 + 1 / 2 * K * (Q - Q0) ^ 2) :
    1 / 2 * K * (Q - Q0) ^ 2 * (2 * (K * Q0 ^ 2)) = (E0 - 1 / 2 * K * Q0 ^ 2) ^ 2 := by
  have e : E0 - 1 / 2 * K * Q0 ^ 2 = K * Q0 * (Q - Q0) := by linarith [h, (by ring :
    1 / 2 * K * (Q - Q0) ^ 2 = 1 / 2 * K * Q ^ 2 - K * Q * Q0 + 1 / 2 * K * Q0 ^ 2),
    (by ring : K * Q0 * (Q - Q0) = K * Q * Q0 - K * Q0 ^ 2)]
  rw [e]; ring

/-- bimolecular decay: `n = n₀/(1 + α n₀ t)` solves `n' = −α n²` -/
theorem bimolecular (n0 α t : ℝ) (h : 1 + α * n0 * t ≠ 0) :
    HasDerivAt (fun t => n0 / (1 + α * n0 * t)) (-α * (n0 / (1 + α * n0 * t)) ^ 2) t := by
  have h1 : HasDerivAt (fun t : ℝ => 1 + α * n0 * t) (α * n0) t := by
    simpa using ((hasDerivAt_id t).const_mul (α * n0)).const_add 1
  have h2 := (hasDerivAt_const t n0).div h1 h
  convert h2 using 1
  rw [div_pow]
  ring

theorem quantum_deficit (hc la le η : ℝ) (h : 0 < hc) (ha : 0 < la) (he : 0 < le) (hη : η ≤ 1) :
    η * (hc / le) / (hc / la) ≤ la / le := by
  have e : η * (hc / le) / (hc / la) = η * (la / le) * (hc / hc) := by
    field_simp
  rw [e, div_self h.ne', mul_one]
  have : 0 < la / le := div_pos ha he
  nlinarith

theorem shift_value : (0.27 : ℝ) < 1240 / 470 - 1240 / 525 ∧ (1240 / 470 - 1240 / 525 : ℝ) < 0.28 := by
  constructor <;> norm_num

theorem white_led : (0.82 : ℝ) < 460 / 560 ∧ (2 / 3 * (1 - 460 / 560) : ℝ) < 0.12 := by constructor <;> norm_num

theorem lamp : (0.45 : ℝ) < 254 / 555 ∧ (254 / 555 : ℝ) < 0.46 := by constructor <;> norm_num

theorem cathode : (0.25 : ℝ) < 2.7 / (2.9 * 3.7) ∧ (2.7 / (2.9 * 3.7) : ℝ) < 0.26 := by constructor <;> norm_num

/-- volume per activator 1.73/0.24 nm³; the radius 1.20 nm of the equivalent sphere, checked through its volume -/
theorem spacing : 4 / 3 * π * 1.19 ^ 3 < 1.73 / 0.24 ∧ 1.73 / 0.24 < 4 / 3 * π * 1.21 ^ 3 := by
  have a := Real.pi_gt_d4
  have b := Real.pi_lt_d4
  constructor
  · norm_num; linarith
  · norm_num; linarith

/-! ## Thermal quenching -/

def kBeV : ℝ := 8.617333e-5

/-- dark rate, 1/ns -/
def dark (τ : ℝ) : ℝ := 1 / τ - 1 / 94

axiom Ea : ℝ
axiom Ea_bar : 0.45 ≤ Ea ∧ Ea ≤ 0.53

lemma ratio_bounds : (19.1 : ℝ) < dark 9 / dark 63 ∧ dark 9 / dark 63 < 19.3 := by
  unfold dark; constructor <;> norm_num

lemma exp3 : (20.08 : ℝ) < exp 3 ∧ exp 3 < 20.1 := by
  have e : exp (3 : ℝ) = exp 1 * exp 1 * exp 1 := by
    rw [← exp_add, ← exp_add]; norm_num
  have a := Real.exp_one_gt_d9
  have b := Real.exp_one_lt_d9
  have p := Real.exp_pos 1
  have l2 : (7.389 : ℝ) < exp 1 * exp 1 := by nlinarith
  have u2 : exp 1 * exp 1 < (7.3891 : ℝ) := by nlinarith
  rw [e]
  constructor <;> nlinarith

theorem barrier_sharp (E : ℝ) (h : exp (E / kBeV * (1 / 600 - 1 / 860)) = dark 9 / dark 63) :
    (0.478 : ℝ) < E ∧ E < 0.514 := by
  obtain ⟨r1, r2⟩ := ratio_bounds
  obtain ⟨a1, a2⟩ := exp3
  rw [← h] at r1 r2
  have hi : E / kBeV * (1 / 600 - 1 / 860) < 3 := by
    apply Real.exp_lt_exp.mp; linarith
  have lo : (2.8 : ℝ) < E / kBeV * (1 / 600 - 1 / 860) := by
    apply Real.exp_lt_exp.mp
    have s : exp (2.8 : ℝ) * exp 0.2 = exp 3 := by rw [← exp_add]; norm_num
    have q : 1 + 0.2 + (0.2 : ℝ) ^ 2 / 2 ≤ exp 0.2 := Real.quadratic_le_exp_of_nonneg (by norm_num)
    have p := Real.exp_pos 2.8
    norm_num at q
    nlinarith
  have e : E / kBeV * (1 / 600 - 1 / 860) = E * ((1 / 600 - 1 / 860) / kBeV) := by ring
  rw [e] at hi lo
  unfold kBeV at hi lo
  norm_num at hi lo
  constructor <;> linarith

theorem barrier_within_error_bar (E : ℝ) (h : exp (E / kBeV * (1 / 600 - 1 / 860)) = dark 9 / dark 63) :
    0.45 ≤ E ∧ E ≤ 0.53 := by
  obtain ⟨a, b⟩ := barrier_sharp E h
  constructor <;> linarith

end

end WikiPhysics.PhosphorMaterial
