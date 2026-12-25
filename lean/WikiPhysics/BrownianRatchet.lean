import WikiPhysics.Basic

/-!
# Brownian ratchet (מחגר בראוני)

Feynman's model: a forward step needs the energy `ε + w` from the vane reservoir at `T₁`
(`ε` = pawl barrier, `w = Lθ` = work against the load), a backward step needs `ε` from
the pawl at `T₂`. Rates `ν e^{−(ε+w)/kT₁}` and `ν e^{−ε/kT₂}`. Exact checks:
* at equal temperatures and any positive load the backward rate wins (no perpetuum mobile);
* stall condition `(ε+w)/T₁ = ε/T₂ ⇔ w = ε(T₁/T₂ − 1)`, and at stall the efficiency
  `w/(ε+w)` equals the Carnot value `1 − T₂/T₁` (Feynman's quasi-static result; Parrondo &
  Español showed that heat leaking through the axle makes the real efficiency lower);
* with `T₁ > T₂` and a load below stall the ratchet turns forward;
* flashing ratchet: for an asymmetry `a < 1/2` the Gaussian weight at the forward barrier
  `e^{−a²/2σ²}` exceeds that at the backward barrier `e^{−(1−a)²/2σ²}`.

**Experimental axiom**: the stall force of kinesin-1, between 5 and 8 pN. This is *our*
bar, chosen to cover the optical-trap values reported by Svoboda & Block (1994) and
Visscher, Schnitzer & Block (1999). There is no first-principles prediction of this
number; the theorem only checks the second-law bound: one ATP (`ΔG ≥ 50 kJ/mol` under
cellular conditions, our conservative value) per 8 nm step allows at most
`ΔG/d ≈ 10.4 pN`, so every value in the bar is below the bound.
-/

namespace WikiPhysics.BrownianRatchet

open WikiPhysics Real

theorem equal_T_backward (ε w kT : ℝ) (hw : 0 < w) (hkT : 0 < kT) :
    Real.exp (-(ε + w) / kT) < Real.exp (-ε / kT) := by
  apply Real.exp_lt_exp.mpr
  rw [div_lt_div_iff_of_pos_right hkT]; linarith

theorem stall_iff (ε w T₁ T₂ : ℝ) (h1 : 0 < T₁) (h2 : 0 < T₂) :
    (ε + w) / T₁ = ε / T₂ ↔ w = ε * (T₁ / T₂ - 1) := by
  rw [div_eq_div_iff h1.ne' h2.ne']
  constructor
  · intro h; field_simp; linarith
  · intro h; rw [h]; field_simp; ring

theorem carnot_at_stall (ε T₁ T₂ : ℝ) (hε : 0 < ε) (h1 : 0 < T₁) (h2 : 0 < T₂) :
    ε * (T₁ / T₂ - 1) / (ε + ε * (T₁ / T₂ - 1)) = 1 - T₂ / T₁ := by
  field_simp
  have hh := mul_inv_cancel₀ h1.ne'
  linear_combination (T₁ - T₂) * hh

theorem forward_below_stall (ε w k T₁ T₂ : ℝ) (hk : 0 < k) (h1 : 0 < T₁) (h2 : 0 < T₂)
    (hw : (ε + w) / T₁ < ε / T₂) :
    Real.exp (-ε / (k * T₂)) < Real.exp (-(ε + w) / (k * T₁)) := by
  apply Real.exp_lt_exp.mpr
  have e1 : -ε / (k * T₂) = -(ε / T₂) / k := by field_simp
  have e2 : -(ε + w) / (k * T₁) = -((ε + w) / T₁) / k := by field_simp
  rw [e1, e2, div_lt_div_iff_of_pos_right hk]
  linarith

theorem flashing_asymmetry (a σ : ℝ) (ha : 0 < a) (ha2 : a < 1 / 2) (hσ : 0 < σ) :
    Real.exp (-(1 - a) ^ 2 / (2 * σ ^ 2)) < Real.exp (-a ^ 2 / (2 * σ ^ 2)) := by
  apply Real.exp_lt_exp.mpr
  have hd : 0 < 2 * σ ^ 2 := by positivity
  rw [div_lt_div_iff_of_pos_right hd]
  nlinarith

/-- Kinesin-1 stall force (N). -/
axiom F_stall : ℝ
/-- Our bar: 5–8 pN. -/
def stall_bar : Bar := ⟨5e-12, 8e-12⟩
axiom F_stall_bar : stall_bar.mem F_stall

/-- Second-law bound `ΔG / d` with `ΔG = 50 kJ/mol / N_A` and `d = 8 nm`. -/
noncomputable def bound : ℝ := 50e3 / NA / 8e-9

theorem bound_value : (10.3e-12:ℝ) < bound ∧ bound < 10.4e-12 := by
  unfold bound NA; constructor <;> norm_num

theorem stall_below_second_law_bound : F_stall < bound := by
  have h := F_stall_bar.2
  have hb := bound_value.1
  simp only [stall_bar] at h
  linarith

end WikiPhysics.BrownianRatchet
