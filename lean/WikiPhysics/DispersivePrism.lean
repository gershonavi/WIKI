import WikiPhysics.Basic

/-!
# Dispersive prism

Checks for the Hebrew article "מנסרה נפיצה":

* geometry of the ray through the prism: `δ = θ₀ + θ₁' - α` and the thin-prism limit `δ = (n-1)α`;
* minimum deviation: on the symmetric path `n = sin((δ+α)/2) / sin(α/2)`;
* angular dispersion at minimum deviation: `dδ/dn = 2 sin(α/2)/√(1 - n² sin²(α/2))`
  (derivative of `2 arcsin(n s) - α`);
* the Brewster prism: `α = π - 2 θ_B`;
* the Abbe number of N-BK7 from measured indices (`63.9 < V < 64.3`);
* resolving power `R = b |dn/dλ|`: a 25 mm base of N-BK7 resolves the sodium D lines,
  a 7 mm base of SF11 does too.
-/

namespace WikiPhysics.DispersivePrism

open WikiPhysics

/-- Ray geometry: `θ₁ = α - θ₀'`, `θ₂ = θ₁' - α`, `δ = θ₀ + θ₂`. -/
theorem deviation_sum (θ₀ θ₀' θ₁ θ₁' θ₂ α δ : ℝ) (h1 : θ₁ = α - θ₀') (h2 : θ₂ = θ₁' - α)
    (hδ : δ = θ₀ + θ₂) : δ = θ₀ + θ₁' - α := by
  rw [hδ, h2]; ring

/-- Thin prism: with small-angle Snell's law `θ₀ = n θ₀'`, `θ₁' = n θ₁`, the deviation is
`(n-1)α`, independent of the angle of incidence. -/
theorem thin_prism (n α θ₀ θ₀' θ₁ θ₁' : ℝ) (hn : n ≠ 0) (s0 : θ₀ = n * θ₀') (h1 : θ₁ = α - θ₀')
    (s1 : θ₁' = n * θ₁) : θ₀ + θ₁' - α = (n - 1) * α := by
  rw [s1, h1, s0]; ring

/-- Minimum deviation (symmetric path, `θ₀' = θ₁ = α/2`, `θ₀ = θ₁'`): then `δ = 2θ₀ - α`,
i.e. `θ₀ = (δ+α)/2`, and Snell's law `sin θ₀ = n sin(α/2)` gives the refractometer formula. -/
theorem min_deviation (n α δ θ₀ : ℝ) (hs : Real.sin (α / 2) ≠ 0)
    (hδ : δ = 2 * θ₀ - α) (snell : Real.sin θ₀ = n * Real.sin (α / 2)) :
    n = Real.sin ((δ + α) / 2) / Real.sin (α / 2) := by
  have : (δ + α) / 2 = θ₀ := by rw [hδ]; ring
  rw [this, snell, mul_div_assoc, div_self hs, mul_one]

/-- Angular dispersion at minimum deviation: `δ(n) = 2 arcsin(n s) - α` with `s = sin(α/2)`,
so `dδ/dn = 2 s / √(1 - (n s)²)`. -/
theorem min_dev_deriv (s n α : ℝ) (h1 : n * s ≠ -1) (h2 : n * s ≠ 1) :
    HasDerivAt (fun m => 2 * Real.arcsin (m * s) - α)
      (2 * (s / Real.sqrt (1 - (n * s) ^ 2))) n := by
  have hm : HasDerivAt (fun m => m * s) s n := by
    simpa using (hasDerivAt_id n).mul_const s
  have ha := (Real.hasDerivAt_arcsin h1 h2).comp n hm
  have h3 := (ha.const_mul 2).sub_const α
  have e : 2 * (1 / Real.sqrt (1 - (n * s) ^ 2) * s) = 2 * (s / Real.sqrt (1 - (n * s) ^ 2)) := by
    ring
  rw [e] at h3
  exact h3

/-- Brewster prism: both faces at Brewster's angle on the symmetric path. Inside, the ray makes
`π/2 - θ_B` with each normal, and that inner angle is `α/2`; so `α = π - 2θ_B`. -/
theorem brewster_apex (α θB : ℝ) (h : α / 2 = Real.pi / 2 - θB) : α = Real.pi - 2 * θB := by
  linarith

/-- Measured indices of N-BK7 at the d (587.6 nm), F (486.1 nm) and C (656.3 nm) lines. -/
axiom n_d : ℝ
axiom n_F : ℝ
axiom n_C : ℝ
axiom n_d_bar : (pm 1.51680 0.00001).mem n_d
axiom n_F_bar : (pm 1.52238 0.00001).mem n_F
axiom n_C_bar : (pm 1.51432 0.00001).mem n_C

/-- Abbe number `V = (n_d - 1)/(n_F - n_C)` of N-BK7: between 63.9 and 64.3. -/
theorem abbe_bk7 :
    (63.9 : ℝ) < (n_d - 1) / (n_F - n_C) ∧ (n_d - 1) / (n_F - n_C) < (64.3 : ℝ) := by
  obtain ⟨d1, d2⟩ := n_d_bar
  obtain ⟨f1, f2⟩ := n_F_bar
  obtain ⟨c1, c2⟩ := n_C_bar
  simp only [pm] at d1 d2 f1 f2 c1 c2
  have hpos : 0 < n_F - n_C := by linarith
  constructor
  · rw [lt_div_iff₀ hpos]; linarith
  · rw [div_lt_iff₀ hpos]; linarith

/-- The colour spread of a thin N-BK7 prism is `(n_F - n_C) α`, about 1/64 of its deviation
`(n_d - 1) α`: the ratio is the inverse Abbe number. -/
theorem thin_spread (α nF nC nd : ℝ) (hα : α ≠ 0) (hd : nd - 1 ≠ 0) :
    ((nF - 1) * α - (nC - 1) * α) / ((nd - 1) * α) = (nF - nC) / (nd - 1) := by
  field_simp <;> ring

/-- Resolving the sodium D doublet needs `λ/Δλ = 589.3/0.597 ≈ 987`. -/
theorem sodium_R : (980 : ℝ) < 589.3 / 0.597 ∧ (589.3 : ℝ) / 0.597 < 990 := by
  constructor <;> norm_num

/-- Rayleigh: `R = b |dn/dλ|`. N-BK7 near 589 nm has `|dn/dλ| ≈ 0.0415 µm⁻¹ = 41.5 mm⁻¹`,
so a 25 mm base gives `R ≈ 1037 > 990`; SF11 (`151 mm⁻¹`) needs only 7 mm (`R ≈ 1057`). -/
theorem base_lengths : (990 : ℝ) < 25 * 41.5 ∧ (990 : ℝ) < 7 * 151 := by
  constructor <;> norm_num

end WikiPhysics.DispersivePrism
