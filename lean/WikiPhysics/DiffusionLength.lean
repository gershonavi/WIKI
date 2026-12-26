import WikiPhysics.Basic

/-!
# Diffusion length (אורך דיפוזיה)

**No experimental axiom.** The article's numbers are illustrative evaluations with
textbook-typical inputs (mobilities, lifetimes, absorption coefficients of silicon, and a
Haynes–Shockley data set chosen to be of the right order for germanium). None of them is a
comparison with one published measurement with an error bar, so nothing here is an axiom.

What is checked:
* `thermal_voltage`: `k_B · 300 K / e ∈ (0.025851, 0.025853)` V (exact SI constants).
* `exp_profile_deriv`, `exp_profile_ode`: `Δn₀ e^{−x/L}` has derivative `−Δn/L`, and
  `D (1/L)² = 1/τ` exactly when `L² = Dτ` (so `e^{±x/L}` solve `D Δn'' = Δn/τ`).
* `lifetime_moment_antideriv`: `−(t+τ) e^{−t/τ}` is an antiderivative of `(t/τ) e^{−t/τ}`
  (used for `⟨x²⟩ = 2Dτ` over an exponential distribution of lifetimes); its values at 0
  and at large t are not taken as a limit here.
* Drift lengths: with `Q² = v² + 4D/τ`, `drift_root_up` shows that `s₊ = (v+Q)/(2D)` solves
  `D s² − v s − 1/τ = 0`; `drift_lengths_product`: `L_up · L_down = Dτ`;
  `drift_lengths_difference`: `L_down − L_up = vτ`.
* `collection_efficiency`: the junction flux `D C (1/L − α)` of the particular solution with
  `C = Φατ/(1 − α²L²)` equals `Φ αL/(1+αL)`; `particular_solution` checks
  `D C α² − C/τ = −Φα` with `D = L²/τ`.
* Numbers: `D_p = 450 · 0.025852`, `L_p ∈ (0.01078, 0.01079)` cm; `D_n = 1200 · 0.025852`,
  `L ∈ (0.005569, 0.005571)` cm; `Q ∈ (16373, 16374)` cm/s, `L_down ∈ (0.014186, 0.014188)` cm,
  `L_up ∈ (0.0021866, 0.0021868)` cm; Haynes–Shockley `μ = 2000`, `D = 36/ln 2 ∈ (51.93, 51.95)`,
  `D/μ ∈ (0.02596, 0.02598)`, `τ = 25/ln 2 ∈ (36.06, 36.08)` μs; random-walk
  `ℓ²/(3τ_m) ∈ (3.11e-3, 3.12e-3)` m²/s; `η = 1.28/2.28` and `6.12/7.12`; EBIC
  `70/ln 2 ∈ (100.9, 101.1)` μm.

Not checked: the sinh profile for a finite base, `coth(0.2)`, the surface-recombination
boundary condition, the Gaussian solution of the Haynes–Shockley pulse, and the neutron and
exciton diffusion lengths (quoted only as approximate literature values).
-/

namespace WikiPhysics.DiffusionLength
open WikiPhysics

noncomputable section

theorem thermal_voltage : (0.025851 : ℝ) < kB * 300 / e ∧ kB * 300 / e < 0.025853 := by
  unfold kB e
  constructor <;> norm_num

/-! ## The exponential profile -/

theorem exp_profile_deriv (n0 L x : ℝ) (hL : L ≠ 0) :
    HasDerivAt (fun s => n0 * Real.exp (-s / L)) (-(n0 * Real.exp (-x / L)) / L) x := by
  have h1 : HasDerivAt (fun s : ℝ => -s / L) (-1 / L) x := by
    have := (hasDerivAt_id' x).neg.div_const L
    simpa using this
  have h2 := (h1.exp).const_mul n0
  convert h2 using 1
  field_simp

theorem exp_profile_ode (D τ L : ℝ) (hτ : τ ≠ 0) (hL : L ≠ 0) (h : L ^ 2 = D * τ) :
    D * (1 / L) ^ 2 = 1 / τ := by
  have hD : D = L ^ 2 / τ := by field_simp; linarith
  rw [hD]; field_simp

/-- `d/dt [−(t+τ) e^{−t/τ}] = (t/τ) e^{−t/τ}`. -/
theorem lifetime_moment_antideriv (τ t : ℝ) (hτ : τ ≠ 0) :
    HasDerivAt (fun s => -(s + τ) * Real.exp (-s / τ)) (t / τ * Real.exp (-t / τ)) t := by
  have h1 : HasDerivAt (fun s : ℝ => -s / τ) (-1 / τ) t := by
    have := (hasDerivAt_id' t).neg.div_const τ
    simpa using this
  have h2 : HasDerivAt (fun s : ℝ => -(s + τ)) (-1) t :=
    ((hasDerivAt_id' t).add_const τ).neg
  have h3 := h2.mul h1.exp
  convert h3 using 1
  first | (field_simp; ring) | field_simp

/-! ## Diffusion lengths in a drift field -/

theorem drift_root_up (D τ v Q : ℝ) (hD : D ≠ 0) (hτ : τ ≠ 0) (hQ : Q ^ 2 = v ^ 2 + 4 * D / τ) :
    D * ((v + Q) / (2 * D)) ^ 2 - v * ((v + Q) / (2 * D)) - 1 / τ = 0 := by
  have e1 : D * ((v + Q) / (2 * D)) ^ 2 - v * ((v + Q) / (2 * D)) = (Q ^ 2 - v ^ 2) / (4 * D) := by
    first | (field_simp; ring) | field_simp
  rw [e1, hQ]
  first | (field_simp; ring) | field_simp

theorem drift_lengths_product (D τ v Q : ℝ) (hD : 0 < D) (hτ : 0 < τ)
    (hQ : Q ^ 2 = v ^ 2 + 4 * D / τ) (h1 : Q + v ≠ 0) (h2 : Q - v ≠ 0) :
    (2 * D / (Q + v)) * (2 * D / (Q - v)) = D * τ := by
  have hD0 : D ≠ 0 := hD.ne'
  have hτ0 : τ ≠ 0 := hτ.ne'
  have hprod : (Q + v) * (Q - v) = 4 * D / τ := by
    rw [show (Q + v) * (Q - v) = Q ^ 2 - v ^ 2 by ring, hQ]; ring
  rw [div_mul_div_comm, hprod]
  first | (field_simp; ring) | field_simp

theorem drift_lengths_difference (D τ v Q : ℝ) (hD : 0 < D) (hτ : 0 < τ)
    (hQ : Q ^ 2 = v ^ 2 + 4 * D / τ) (h1 : Q + v ≠ 0) (h2 : Q - v ≠ 0) :
    2 * D / (Q - v) - 2 * D / (Q + v) = v * τ := by
  have hD0 : D ≠ 0 := hD.ne'
  have hτ0 : τ ≠ 0 := hτ.ne'
  have hprod : (Q - v) * (Q + v) = 4 * D / τ := by
    rw [show (Q - v) * (Q + v) = Q ^ 2 - v ^ 2 by ring, hQ]; ring
  rw [div_sub_div _ _ h2 h1, show 2 * D * (Q + v) - (Q - v) * (2 * D) = 4 * D * v by ring, hprod]
  first | (field_simp; ring) | field_simp

/-! ## Collection efficiency of a thick base -/

theorem particular_solution (Φ α τ L : ℝ) (hτ : τ ≠ 0) (hden : 1 - α ^ 2 * L ^ 2 ≠ 0) :
    (L ^ 2 / τ) * (Φ * α * τ / (1 - α ^ 2 * L ^ 2)) * α ^ 2
      - (Φ * α * τ / (1 - α ^ 2 * L ^ 2)) / τ = -(Φ * α) := by
  have hτ' : τ * τ⁻¹ = 1 := mul_inv_cancel₀ hτ
  have hK' : (1 - α ^ 2 * L ^ 2) * (1 - α ^ 2 * L ^ 2)⁻¹ = 1 := mul_inv_cancel₀ hden
  simp only [div_eq_mul_inv]
  linear_combination (Φ * α ^ 3 * L ^ 2 * (1 - α ^ 2 * L ^ 2)⁻¹ - Φ * α * (1 - α ^ 2 * L ^ 2)⁻¹) * hτ'
    - Φ * α * hK'

theorem collection_efficiency (Φ α L D : ℝ) (hL : 0 < L) (hD : 0 < D) (hα : 0 < α)
    (h1 : α * L ≠ 1) :
    D * (Φ * α * (L ^ 2 / D) / (1 - α ^ 2 * L ^ 2)) * (1 / L - α)
      = Φ * (α * L / (1 + α * L)) := by
  have hL0 : L ≠ 0 := hL.ne'
  have hD0 : D ≠ 0 := hD.ne'
  have hm : 1 - α * L ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  have hp0 : 0 < 1 + α * L := by have := mul_pos hα hL; linarith
  have hp : 1 + α * L ≠ 0 := hp0.ne'
  have hf : 1 - α ^ 2 * L ^ 2 = (1 - α * L) * (1 + α * L) := by ring
  rw [hf]
  first | (field_simp; ring) | field_simp

/-! ## Worked numbers -/

theorem holes_D : 450 * (0.025852 : ℝ) = 11.6334 := by norm_num

theorem holes_L : (0.01078 : ℝ) < Real.sqrt (11.6334 * 10e-6) ∧
    Real.sqrt (11.6334 * 10e-6) < 0.01079 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem electrons_D : 1200 * (0.025852 : ℝ) = 31.0224 := by norm_num

theorem electrons_L : (0.005569 : ℝ) < Real.sqrt (31.0224 * 1e-6) ∧
    Real.sqrt (31.0224 * 1e-6) < 0.005571 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- `Q = √(v² + 4D/τ)` for v = 12000 cm/s, D = 31.0224 cm²/s, τ = 1 μs. -/
def Qnum : ℝ := Real.sqrt ((12000 : ℝ) ^ 2 + 4 * 31.0224 / 1e-6)

theorem Q_bounds : (16373 : ℝ) < Qnum ∧ Qnum < 16374 := by
  unfold Qnum
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem L_down_bounds : (0.014186 : ℝ) < 2 * 31.0224 / (Qnum - 12000) ∧
    2 * 31.0224 / (Qnum - 12000) < 0.014188 := by
  obtain ⟨q1, q2⟩ := Q_bounds
  have hp : (0 : ℝ) < Qnum - 12000 := by linarith
  constructor
  · rw [lt_div_iff₀ hp]
    have hq : Qnum < 16373.45 := by
      unfold Qnum; rw [Real.sqrt_lt' (by norm_num)]; norm_num
    nlinarith
  · rw [div_lt_iff₀ hp]
    have hq : 16373.43 < Qnum := by
      unfold Qnum; rw [Real.lt_sqrt (by norm_num)]; norm_num
    nlinarith

theorem L_up_bounds : (0.0021866 : ℝ) < 2 * 31.0224 / (Qnum + 12000) ∧
    2 * 31.0224 / (Qnum + 12000) < 0.0021868 := by
  obtain ⟨q1, q2⟩ := Q_bounds
  have hp : (0 : ℝ) < Qnum + 12000 := by linarith
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

/-! ## Haynes–Shockley numbers -/

theorem hs_mobility : (0.5 : ℝ) / (10 * 25e-6) / 1 = 2000 := by norm_num

/-- `(v Δt)² / (16 t_d) = 36` cm²/s, so `D = 36 / ln 2`. -/
theorem hs_D_formula : ((2e4 : ℝ) * 6e-6) ^ 2 / (16 * 25e-6) = 36 := by norm_num

theorem hs_D_bounds : (51.93 : ℝ) < 36 / Real.log 2 ∧ 36 / Real.log 2 < 51.95 := by
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  have hp : 0 < Real.log 2 := by linarith
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

theorem hs_einstein : (0.02596 : ℝ) < 36 / Real.log 2 / 2000 ∧ 36 / Real.log 2 / 2000 < 0.02598 := by
  obtain ⟨a, b⟩ := hs_D_bounds
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith

theorem hs_lifetime : (36.06 : ℝ) < 25 / Real.log 2 ∧ 25 / Real.log 2 < 36.08 := by
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  have hp : 0 < Real.log 2 := by linarith
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

/-! ## Random walk, collection and EBIC numbers -/

theorem random_walk_D : (3.11e-3 : ℝ) < (4.07e-8) ^ 2 / (3 * 1.774e-13) ∧
    (4.07e-8 : ℝ) ^ 2 / (3 * 1.774e-13) < 3.12e-3 := by
  constructor <;> norm_num

theorem eta_1000nm : (0.561 : ℝ) < 1.28 / 2.28 ∧ (1.28 : ℝ) / 2.28 < 0.562 := by
  constructor <;> norm_num

theorem eta_900nm : (0.859 : ℝ) < 6.12 / 7.12 ∧ (6.12 : ℝ) / 7.12 < 0.860 := by
  constructor <;> norm_num

theorem ebic_length : (100.9 : ℝ) < 70 / Real.log 2 ∧ 70 / Real.log 2 < 101.1 := by
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  have hp : 0 < Real.log 2 := by linarith
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

end

end WikiPhysics.DiffusionLength
