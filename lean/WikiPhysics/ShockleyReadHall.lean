import WikiPhysics.Basic

/-!
# Shockley–Read–Hall model (מודל שוקלי–ריד–הול)

**No experimental axiom.** The article's numbers use textbook-typical inputs (n_i of silicon,
capture cross sections of order 10⁻¹⁵ cm², a gold-like midgap level, N_c of silicon). They
illustrate the formulas; none of them is compared with one measurement with a published
error bar.

What is checked (exact algebra):
* `emission_detailed_balance`: with `n₀ = n_i e^{(E_F−E_i)/kT}` and
  `(1−f₀)/f₀ = e^{(E_t−E_F)/kT}`, the emission rate `c_n n₀ (1−f₀)/f₀` equals
  `c_n n_i e^{(E_t−E_i)/kT} = c_n n₁` (the Fermi level cancels).
* `n1_p1`: `n₁ p₁ = n_i²`.
* `occupancy_balance`: the steady-state occupancy
  `f = (cₙn + c_p p₁)/(cₙ(n+n₁) + c_p(p+p₁))` makes the electron and hole capture rates equal;
  `srh_rate`: both equal `cₙc_p(np − n₁p₁)/(cₙ(n+n₁) + c_p(p+p₁))`;
  `srh_tau_form`: multiplied by `N_t`, this is `(np − n₁p₁)/(τ_p(n+n₁) + τ_n(p+p₁))` with
  `τ_n = 1/(cₙN_t)`, `τ_p = 1/(c_pN_t)`.
* `numerator_injection`: `(n₀+Δ)(p₀+Δ) − n₀p₀ = Δ(n₀+p₀+Δ)`, and `tau_injection`: the
  exact injection-dependent lifetime formula.
* `cosh_form`: `n_i e^u + n_i e^{−u} = 2 n_i cosh u`; `am_gm`: `x + 1/x ≥ 2` for `x > 0`;
  `midgap_maximal`: the depletion generation rate `n_i/(τ(x + 1/x))` is at most `n_i/(2τ)`.
* Numbers: lifetimes of 10.1, 60 and 109 μs at three injection levels; `G = n_i/(2τ)`,
  `J_gen ≈ 7.73 × 10⁻⁸ A/cm²`; `L_p = √(12 × 10⁻⁶) ∈ (0.003464, 0.003465)` cm and
  `J_diff ∈ (5.16, 5.18) × 10⁻¹²` A/cm²; the gold lifetime `1/(σ v N) = 10⁻⁷ s`;
  the 300 → 400 K lifetime ratio `32.18/2.805 · √(3/4) ∈ (9.93, 9.94)`.

Not checked: the values of `cosh(0.1/kT)` and of `n₁` from `e^{−0.25/kT}` (exponentials of
large arguments), the DLTS emission rates, and the gold level positions (approximate
literature values).
-/

namespace WikiPhysics.ShockleyReadHall
open WikiPhysics

noncomputable section

/-! ## Detailed balance -/

theorem emission_detailed_balance (cn ni EF Ei Et kT : ℝ) :
    cn * (ni * Real.exp ((EF - Ei) / kT)) * Real.exp ((Et - EF) / kT)
      = cn * (ni * Real.exp ((Et - Ei) / kT)) := by
  have h : (EF - Ei) / kT + (Et - EF) / kT = (Et - Ei) / kT := by ring
  rw [mul_assoc, mul_assoc, ← Real.exp_add, h]

theorem n1_p1 (ni u : ℝ) : (ni * Real.exp u) * (ni * Real.exp (-u)) = ni ^ 2 := by
  have h : Real.exp u * Real.exp (-u) = 1 := by
    rw [← Real.exp_add]; simp
  calc (ni * Real.exp u) * (ni * Real.exp (-u)) = ni ^ 2 * (Real.exp u * Real.exp (-u)) := by ring
    _ = ni ^ 2 := by rw [h]; ring

/-! ## Steady-state occupancy and the SRH rate -/

theorem srh_rate (cn cp n p n1 p1 : ℝ) (hden : cn * (n + n1) + cp * (p + p1) ≠ 0) :
    cn * ((1 - (cn * n + cp * p1) / (cn * (n + n1) + cp * (p + p1))) * n
        - (cn * n + cp * p1) / (cn * (n + n1) + cp * (p + p1)) * n1)
      = cn * cp * (n * p - n1 * p1) / (cn * (n + n1) + cp * (p + p1)) := by
  field_simp
  ring

theorem srh_rate_holes (cn cp n p n1 p1 : ℝ) (hden : cn * (n + n1) + cp * (p + p1) ≠ 0) :
    cp * ((cn * n + cp * p1) / (cn * (n + n1) + cp * (p + p1)) * p
        - (1 - (cn * n + cp * p1) / (cn * (n + n1) + cp * (p + p1))) * p1)
      = cn * cp * (n * p - n1 * p1) / (cn * (n + n1) + cp * (p + p1)) := by
  field_simp
  ring

theorem occupancy_balance (cn cp n p n1 p1 : ℝ) (hden : cn * (n + n1) + cp * (p + p1) ≠ 0) :
    cn * ((1 - (cn * n + cp * p1) / (cn * (n + n1) + cp * (p + p1))) * n
        - (cn * n + cp * p1) / (cn * (n + n1) + cp * (p + p1)) * n1)
      = cp * ((cn * n + cp * p1) / (cn * (n + n1) + cp * (p + p1)) * p
        - (1 - (cn * n + cp * p1) / (cn * (n + n1) + cp * (p + p1))) * p1) := by
  rw [srh_rate cn cp n p n1 p1 hden, srh_rate_holes cn cp n p n1 p1 hden]

theorem srh_tau_form (cn cp Nt n p n1 p1 : ℝ) (hn : 0 < cn) (hp : 0 < cp) (hN : 0 < Nt)
    (hn1 : 0 ≤ n + n1) (hp1 : 0 ≤ p + p1) (hpos : 0 < cn * (n + n1) + cp * (p + p1)) :
    Nt * (cn * cp * (n * p - n1 * p1) / (cn * (n + n1) + cp * (p + p1)))
      = (n * p - n1 * p1) / (1 / (cp * Nt) * (n + n1) + 1 / (cn * Nt) * (p + p1)) := by
  have hcn : cn ≠ 0 := hn.ne'
  have hcp : cp ≠ 0 := hp.ne'
  have hNt : Nt ≠ 0 := hN.ne'
  have hd : cn * (n + n1) + cp * (p + p1) ≠ 0 := hpos.ne'
  have hd2 : 1 / (cp * Nt) * (n + n1) + 1 / (cn * Nt) * (p + p1)
      = (cn * (n + n1) + cp * (p + p1)) / (cn * cp * Nt) := by
    first | (field_simp; ring) | field_simp
  rw [hd2]
  first | (field_simp; ring) | field_simp

/-! ## Injection dependence -/

theorem numerator_injection (n0 p0 Δ : ℝ) :
    (n0 + Δ) * (p0 + Δ) - n0 * p0 = Δ * (n0 + p0 + Δ) := by ring

/-- Exact SRH lifetime `Δ/U` as a function of the injection level, using `n₀p₀ = n₁p₁`. -/
theorem tau_injection (n0 p0 n1 p1 Δ τn τp : ℝ) (heq : n0 * p0 = n1 * p1) (hΔ : 0 < Δ)
    (hs : 0 < n0 + p0 + Δ) (hD : 0 < τp * (n0 + Δ + n1) + τn * (p0 + Δ + p1)) :
    Δ / (((n0 + Δ) * (p0 + Δ) - n1 * p1) / (τp * (n0 + Δ + n1) + τn * (p0 + Δ + p1)))
      = (τp * (n0 + n1 + Δ) + τn * (p0 + p1 + Δ)) / (n0 + p0 + Δ) := by
  have hnum : (n0 + Δ) * (p0 + Δ) - n1 * p1 = Δ * (n0 + p0 + Δ) := by
    rw [← heq]; ring
  rw [hnum]
  have h1 : Δ ≠ 0 := hΔ.ne'
  have h2 : n0 + p0 + Δ ≠ 0 := hs.ne'
  have h3 : τp * (n0 + Δ + n1) + τn * (p0 + Δ + p1) ≠ 0 := hD.ne'
  first | (field_simp; ring) | field_simp

/-! ## Midgap traps -/

theorem cosh_form (ni u : ℝ) : ni * Real.exp u + ni * Real.exp (-u) = 2 * ni * Real.cosh u := by
  rw [Real.cosh_eq]; ring

theorem am_gm (x : ℝ) (hx : 0 < x) : 2 ≤ x + 1 / x := by
  have hx0 : x ≠ 0 := hx.ne'
  have key : x + 1 / x - 2 = (x - 1) ^ 2 / x := by
    first | (field_simp; ring) | field_simp
  have : 0 ≤ (x - 1) ^ 2 / x := div_nonneg (sq_nonneg _) hx.le
  linarith

theorem midgap_maximal (ni τ x : ℝ) (hni : 0 ≤ ni) (hτ : 0 < τ) (hx : 0 < x) :
    ni / (τ * (x + 1 / x)) ≤ ni / (2 * τ) := by
  have h2 := am_gm x hx
  have hpos1 : 0 < τ * (x + 1 / x) := by
    have : 0 < x + 1 / x := by linarith
    exact mul_pos hτ this
  have hpos2 : 0 < 2 * τ := by linarith
  rw [div_le_div_iff₀ hpos1 hpos2]
  have h3 : 2 * τ ≤ τ * (x + 1 / x) := by nlinarith
  exact mul_le_mul_of_nonneg_left h3 hni

/-! ## Worked numbers -/

def ni300 : ℝ := 9.65e9

theorem tau_low : (10.09e-6 : ℝ) <
    (100e-6 * (9312.25 + ni300 + 1e13) + 10e-6 * (1e16 + ni300 + 1e13)) / (9312.25 + 1e16 + 1e13) ∧
    (100e-6 * (9312.25 + ni300 + 1e13) + 10e-6 * (1e16 + ni300 + 1e13)) / (9312.25 + 1e16 + 1e13)
      < 10.11e-6 := by
  unfold ni300; constructor <;> norm_num

theorem tau_mid : (59.99e-6 : ℝ) <
    (100e-6 * (9312.25 + ni300 + 1e16) + 10e-6 * (1e16 + ni300 + 1e16)) / (9312.25 + 1e16 + 1e16) ∧
    (100e-6 * (9312.25 + ni300 + 1e16) + 10e-6 * (1e16 + ni300 + 1e16)) / (9312.25 + 1e16 + 1e16)
      < 60.01e-6 := by
  unfold ni300; constructor <;> norm_num

theorem tau_high : (108.9e-6 : ℝ) <
    (100e-6 * (9312.25 + ni300 + 1e18) + 10e-6 * (1e16 + ni300 + 1e18)) / (9312.25 + 1e16 + 1e18) ∧
    (100e-6 * (9312.25 + ni300 + 1e18) + 10e-6 * (1e16 + ni300 + 1e18)) / (9312.25 + 1e16 + 1e18)
      < 109.1e-6 := by
  unfold ni300; constructor <;> norm_num

theorem generation_rate : ni300 / (2 * 1e-6) = 4.825e15 := by unfold ni300; norm_num

theorem generation_current : (7.72e-8 : ℝ) < e * 4.825e15 * 1e-4 ∧ e * 4.825e15 * 1e-4 < 7.74e-8 := by
  unfold e; constructor <;> norm_num

theorem Lp_bounds : (0.003464 : ℝ) < Real.sqrt (12 * 1e-6) ∧ Real.sqrt (12 * 1e-6) < 0.003465 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem diffusion_current : (5.16e-12 : ℝ) < e * ni300 ^ 2 * 12 / (Real.sqrt (12 * 1e-6) * 1e16) ∧
    e * ni300 ^ 2 * 12 / (Real.sqrt (12 * 1e-6) * 1e16) < 5.18e-12 := by
  obtain ⟨l1, l2⟩ := Lp_bounds
  have hp : 0 < Real.sqrt (12 * 1e-6) * 1e16 := by positivity
  unfold e ni300
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

theorem gold_lifetime : 1 / ((1e-15 : ℝ) * 1e7 * 1e15) = 1e-7 := by norm_num

theorem temperature_ratio : (9.93 : ℝ) < 32.18 / 2.805 * Real.sqrt (3 / 4) ∧
    32.18 / 2.805 * Real.sqrt (3 / 4) < 9.94 := by
  have s1 : (0.8660 : ℝ) < Real.sqrt (3 / 4) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have s2 : Real.sqrt (3 / 4) < (0.86603 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> nlinarith

end

end WikiPhysics.ShockleyReadHall
