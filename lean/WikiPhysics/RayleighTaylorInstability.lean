import WikiPhysics.Basic

/-!
# Rayleigh–Taylor instability (אי-יציבות ריילי–טיילור)

**Experimental axiom:** the growth coefficient of the turbulent mixing layer, `h = α A g t²`, in experiments:
`α = 0.057 ± 0.008` (value and error as compiled and published by Dimonte et al., Phys. Fluids 16, 1668, 2004).
* `simulations_excluded`: the value of the three-dimensional simulations compared in the same paper, `0.025 ± 0.003`,
  lies outside the bar even at its upper end, so experiment and those simulations disagree;
* `free_fall_excluded`: free fall, `α = 1/2`, is excluded too.
The theory in the article does not predict `α`, so there is no `within_error_bar` theorem here.

Derivations:
* `equation_of_motion`: the balance `(ρ₁+ρ₂) a''/(2k) = Δρ g a/2 − γ k² a/2` gives `a'' = (A g k − γk³/(ρ₁+ρ₂)) a`;
* `exponential_solves`: `e^{σt}` solves `a'' = σ² a`;
* `cutoff`: the rate vanishes exactly at `γ k² = Δρ g`;
* `fastest`: with `γ k_c² = Δρ g` and `3k² = k_c²` the squared rate is `(2/3) A g k`, and `rate_le_fastest` shows it is maximal;
* `mixing_solves`: `h = α A g t²` satisfies `h'² = 4 α A g h`.
Worked numbers: water above air, water above oil, a fusion capsule, the mixing depth.

Not checked: the numerical simulation in the figure and the growth factor 1200 of the capsule.
-/

namespace WikiPhysics.RayleighTaylorInstability

open WikiPhysics

noncomputable section

axiom alpha : ℝ
axiom alpha_measured : (pm 0.057 0.008).mem alpha

theorem simulations_excluded (s : ℝ) (h : (pm 0.025 0.003).mem s) : s < alpha := by
  obtain ⟨_, h2⟩ := h
  obtain ⟨h3, _⟩ := alpha_measured
  have h2' : s ≤ (0.025 : ℝ) + 0.003 := h2
  have h3' : (0.057 : ℝ) - 0.008 ≤ alpha := h3
  linarith

theorem free_fall_excluded : alpha < 1 / 2 := by
  obtain ⟨_, h2⟩ := alpha_measured
  have h2' : alpha ≤ (0.057 : ℝ) + 0.008 := h2
  linarith

theorem equation_of_motion (r1 r2 g γ k a a'' : ℝ) (hr : 0 < r1 + r2) (hk : 0 < k)
    (h : (r1 + r2) * a'' / (2 * k) = (r1 - r2) * g * a / 2 - γ * k ^ 2 * a / 2) :
    a'' = ((r1 - r2) / (r1 + r2) * g * k - γ * k ^ 3 / (r1 + r2)) * a := by
  have hr' := hr.ne'
  have hk' := hk.ne'
  have h2 : (r1 + r2) * a'' = k * ((r1 - r2) * g * a - γ * k ^ 2 * a) := by
    have e : (r1 + r2) * a'' = (r1 + r2) * a'' / (2 * k) * (2 * k) := by field_simp
    rw [e, h]; ring
  have e2 : ((r1 - r2) / (r1 + r2) * g * k - γ * k ^ 3 / (r1 + r2)) * a
      = (k * ((r1 - r2) * g * a - γ * k ^ 2 * a)) / (r1 + r2) := by
    first | (field_simp; ring) | field_simp
  rw [e2, eq_div_iff hr', ← h2]; ring

theorem exponential_solves (s t : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (s * t)) (s * Real.exp (s * t)) t ∧
    HasDerivAt (fun t : ℝ => s * Real.exp (s * t)) (s ^ 2 * Real.exp (s * t)) t := by
  have h : HasDerivAt (fun t : ℝ => Real.exp (s * t)) (s * Real.exp (s * t)) t := by
    have h1 : HasDerivAt (fun t : ℝ => s * t) (s * 1) t := (hasDerivAt_id t).const_mul s
    have h2 := h1.exp
    convert h2 using 1
    ring
  refine ⟨h, ?_⟩
  have h3 := h.const_mul s
  convert h3 using 1
  ring

/-- `F k = Δρ g k − γ k³` is `(ρ₁+ρ₂)` times the squared growth rate -/
theorem cutoff (D g γ k : ℝ) (hk : k ≠ 0) : D * g * k - γ * k ^ 3 = 0 ↔ γ * k ^ 2 = D * g := by
  constructor
  · intro h
    have : k * (D * g - γ * k ^ 2) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hk
    · linarith
  · intro h
    have : D * g * k - γ * k ^ 3 = k * (D * g - γ * k ^ 2) := by ring
    rw [this, h]; ring

theorem fastest (D g γ k kc : ℝ) (h1 : γ * kc ^ 2 = D * g) (h2 : 3 * k ^ 2 = kc ^ 2) :
    D * g * k - γ * k ^ 3 = 2 / 3 * (D * g * k) := by
  rw [← h1, ← h2]; ring

theorem rate_le_fastest (γ q k : ℝ) (hγ : 0 ≤ γ) (hq : 0 ≤ q) (hk : 0 ≤ k) :
    γ * (3 * q ^ 2) * k - γ * k ^ 3 ≤ γ * (3 * q ^ 2) * q - γ * q ^ 3 := by
  have : 0 ≤ γ * ((q - k) ^ 2 * (2 * q + k)) := by positivity
  nlinarith

theorem mixing_solves (α A g t : ℝ) :
    HasDerivAt (fun t : ℝ => α * A * g * t ^ 2) (2 * α * A * g * t) t ∧
    (2 * α * A * g * t) ^ 2 = 4 * α * A * g * (α * A * g * t ^ 2) := by
  constructor
  · have h := (hasDerivAt_pow 2 t).const_mul (α * A * g)
    convert h using 1
    norm_num; ring
  · ring

/-- water above air: a length whose square is `γ/(Δρ g)`, times `2π` and `2π√3` -/
theorem water_air (l s : ℝ) (hl : 0 < l) (h : l ^ 2 = 0.0728 / (998.8 * 9.81)) (hs : 0 < s) (h3 : s ^ 2 = 3) :
    (0.0171 : ℝ) < 2 * Real.pi * l ∧ 2 * Real.pi * l < (0.0172 : ℝ) ∧
    (0.0295 : ℝ) < 2 * Real.pi * l * s ∧ 2 * Real.pi * l * s < (0.0298 : ℝ) := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have l1 : (0.002725 : ℝ) < l := by
    by_contra hc
    push_neg at hc
    have := pow_le_pow_left₀ hl.le hc 2
    rw [h] at this; norm_num at this
  have l2 : l < (0.002727 : ℝ) := by
    by_contra hc
    push_neg at hc
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 0.002727) hc 2
    rw [h] at this; norm_num at this
  have s1 : (1.73 : ℝ) < s := by nlinarith
  have s2 : s < (1.733 : ℝ) := by nlinarith
  have a1 : (0.01712 : ℝ) < 2 * Real.pi * l := by nlinarith
  have a2 : 2 * Real.pi * l < (0.01714 : ℝ) := by nlinarith
  refine ⟨by linarith, by linarith, by nlinarith, by nlinarith⟩

/-- fastest growth rate at 29.66 mm, 1/s -/
theorem water_air_rate (r : ℝ) (hr : 0 < r)
    (h : r ^ 2 = 2 / 3 * 9.81 * (998.8 / 1001.2) * (2 * Real.pi / 0.02966)) :
    (37 : ℝ) < r ∧ r < (37.4 : ℝ) := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have b1 : (1380 : ℝ) < r ^ 2 := by rw [h]; norm_num; linarith
  have b2 : r ^ 2 < (1384 : ℝ) := by rw [h]; norm_num; linarith
  constructor <;> nlinarith

/-- water above oil, wavelength 10 cm -/
theorem water_oil (r : ℝ) (hr : 0 < r)
    (h : r ^ 2 = 9.81 * 62.83 * (80 / 1920) - 0.03 * 62.83 ^ 3 / 1920) :
    (4.66 : ℝ) < r ∧ r < (4.68 : ℝ) := by
  have b1 : (21.8 : ℝ) < r ^ 2 := by rw [h]; norm_num
  have b2 : r ^ 2 < (21.82 : ℝ) := by rw [h]; norm_num
  constructor <;> nlinarith

/-- capsule: rate squared in 1/ns² -/
theorem capsule (r : ℝ) (hr : 0 < r) (h : r ^ 2 = 1e14 * (2 * Real.pi / 50e-6) / 1e18) :
    (3.54 : ℝ) < r ∧ r < (3.55 : ℝ) := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have b1 : (12.56 : ℝ) < r ^ 2 := by rw [h]; norm_num; linarith
  have b2 : r ^ 2 < (12.57 : ℝ) := by rw [h]; norm_num; linarith
  constructor <;> nlinarith

theorem mixing_depth : (0.27 : ℝ) < 0.057 * 0.5 * 9.81 * 1 ^ 2 ∧ 0.057 * 0.5 * 9.81 * 1 ^ 2 < (0.29 : ℝ) := by
  constructor <;> norm_num

end

end WikiPhysics.RayleighTaylorInstability
