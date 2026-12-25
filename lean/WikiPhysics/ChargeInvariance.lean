import WikiPhysics.Basic

/-!
# Charge invariance (אינווריאנטיות המטען)

**Experimental axiom**: the neutrality of helium atoms, `|q_He| ≤ 2 × 10⁻²⁰ e`, of the order
of the gas-efflux limits of King (1960) for H₂ and He; the bar is *ours* (rounded, not the
exact published number). Toy model of a velocity-dependent charge,
`q_e(v) = −e(1 + k v²/c²)`, with the nuclear charge unchanged and the 1s electrons of helium
moving with `⟨v²⟩/c² ≈ (Z_eff α)² = 1.516 × 10⁻⁴` (`Z_eff = 27/16`): then
`q_He = −2 e k ⟨v²⟩/c²`, and the bar forces `|k| ≤ 6.7 × 10⁻¹⁷` (`velocity_dependence_bounded`);
charge invariance (`k = 0`) predicts `q_He = 0`, inside the bar (`invariance_within_error_bar`).

Exact checks:
* a body with rest density `ρ₀` and rest volume `V₀` moving with Lorentz factor `γ` has density
  `γρ₀` and volume `V₀/γ`, so the same charge `ρ₀V₀`;
* `γ(0.6 c) = 1/√0.64 = 1.25`;
* a rigidly moving charge distribution `ρ(t, x) = f(x − vt)` with current `J = vρ` satisfies the
  continuity equation `∂ₜρ + ∂ₓJ = 0` (computed with `HasDerivAt`).
-/

namespace WikiPhysics.ChargeInvariance

open WikiPhysics Real

theorem moving_body (γ ρ0 V0 : ℝ) (hγ : γ ≠ 0) : (γ * ρ0) * (V0 / γ) = ρ0 * V0 := by
  field_simp

theorem gamma_06 : 1 / Real.sqrt (1 - 0.6 ^ 2) = (1.25:ℝ) := by
  have : Real.sqrt (1 - 0.6 ^ 2) = 0.8 := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]; norm_num
  rw [this]; norm_num

theorem continuity (f : ℝ → ℝ) (f' : ℝ) (v t x : ℝ) (hf : HasDerivAt f f' (x - v * t)) :
    HasDerivAt (fun s => f (x - v * s)) (-v * f') t ∧
      HasDerivAt (fun y => v * f (y - v * t)) (v * f') x ∧ (-v * f') + v * f' = 0 := by
  refine ⟨?_, ?_, by ring⟩
  · have h1 : HasDerivAt (fun s => x - v * s) (-v) t := by
      simpa using ((hasDerivAt_id t).const_mul v).const_sub x
    have := hf.comp t h1
    convert this using 1; ring
  · have h1 : HasDerivAt (fun y => y - v * t) 1 x := by
      simpa using (hasDerivAt_id x).sub_const (v * t)
    have := (hf.comp x h1).const_mul v
    convert this using 1; ring

/-- `⟨v²⟩/c²` of a helium 1s electron, `(27/16 · α)²` with `α = 1/137.035999`. -/
noncomputable def v2 : ℝ := (27 / 16 / 137.035999) ^ 2

theorem v2_value : (1.51e-4:ℝ) < v2 ∧ v2 < 1.52e-4 := by unfold v2; constructor <;> norm_num

axiom q_He : ℝ
def he_bar : Bar := pm 0 2e-20
axiom q_He_bar : he_bar.mem q_He

noncomputable def q_model (k : ℝ) : ℝ := -2 * k * v2

theorem invariance_within_error_bar : he_bar.mem (q_model 0) := by
  simp only [he_bar, pm, Bar.mem, q_model]; norm_num

theorem velocity_dependence_bounded (k : ℝ) (h : he_bar.mem (q_model k)) : |k| ≤ 6.7e-17 := by
  simp only [he_bar, pm, Bar.mem, q_model] at h
  have hv := v2_value
  rw [abs_le]
  constructor <;> nlinarith [h.1, h.2, hv.1, hv.2]

end WikiPhysics.ChargeInvariance
