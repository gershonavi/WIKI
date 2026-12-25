import WikiPhysics.Basic

/-!
# Circuit quantum electrodynamics (אלקטרודינמיקה קוונטית של מעגלים)

**Experimental axioms:** the parameters of Wallraff et al. (2004), the first strong-coupling
experiment: `g/2π = 5.8 MHz`, `κ/2π = 0.8 MHz`, `γ/2π = 0.7 MHz` (as reported; we attach
"our" bars `±0.2`, `±0.1`, `±0.1` MHz). `strong_coupling_within_bars`: for every value in
the bars `g > κ` and `g > γ`, and the cooperativity `g²/(κγ)` exceeds 30. This is a
consistency check of the strong-coupling criterion, not a first-principles prediction of g.

Exact checks:
* `jc_eigenvalues`: in the Jaynes–Cummings block `{|g, n+1⟩, |e, n⟩}`, the numbers
  `λ± = (a+b)/2 ± √((a−b)²/4 + g²(n+1))` satisfy the characteristic equation
  `(λ − a)(λ − b) = g²(n+1)`; on resonance (`a = b`) the splitting is `2g√(n+1)`;
* `dispersive_shift`: `χ = g²/Δ` for `g/2π = 100 MHz`, `Δ/2π = 1 GHz` gives 10 MHz; the
  transmon formula `g²α/(Δ(Δ+α))` with `α/2π = −300 MHz` gives `−30/7 ≈ −4.29` MHz;
* `resonator_length`: `λ/2` CPW on silicon, `ε_eff = 6.35`, 6 GHz: `L = c/(2f√ε_eff) ∈ (9.9, 9.95)` mm;
* `thermal_exponent`: `h f/(k_B T)` at 6 GHz and 20 mK lies in (14.39, 14.41) (exact SI h, k_B).
-/

namespace WikiPhysics.CircuitQED

open WikiPhysics

theorem jc_eigenvalues (a b g m : ℝ) (hm : 0 ≤ m) (sgn : ℝ) (hs : sgn = 1 ∨ sgn = -1) :
    ((a + b) / 2 + sgn * Real.sqrt ((a - b) ^ 2 / 4 + g ^ 2 * m) - a) *
      ((a + b) / 2 + sgn * Real.sqrt ((a - b) ^ 2 / 4 + g ^ 2 * m) - b) = g ^ 2 * m := by
  have hq : 0 ≤ (a - b) ^ 2 / 4 + g ^ 2 * m := by positivity
  have hsq := Real.sq_sqrt hq
  have hs2 : sgn ^ 2 = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
  have e : ((a + b) / 2 + sgn * Real.sqrt ((a - b) ^ 2 / 4 + g ^ 2 * m) - a) *
      ((a + b) / 2 + sgn * Real.sqrt ((a - b) ^ 2 / 4 + g ^ 2 * m) - b)
      = sgn ^ 2 * (Real.sqrt ((a - b) ^ 2 / 4 + g ^ 2 * m)) ^ 2 - (a - b) ^ 2 / 4 := by ring
  rw [e, hs2, hsq]; ring

theorem resonant_splitting (g m : ℝ) (hg : 0 ≤ g) (hm : 0 ≤ m) :
    2 * Real.sqrt ((0:ℝ) ^ 2 / 4 + g ^ 2 * m) = 2 * g * Real.sqrt m := by
  rw [show (0:ℝ) ^ 2 / 4 + g ^ 2 * m = g ^ 2 * m by ring, Real.sqrt_mul (sq_nonneg g),
    Real.sqrt_sq hg]; ring

theorem dispersive_shift :
    (100:ℝ) ^ 2 / 1000 = 10 ∧ (100:ℝ) ^ 2 * (-300) / (1000 * (1000 + (-300))) = -30 / 7 := by
  constructor <;> norm_num

theorem resonator_length :
    (9.9e-3:ℝ) < c / (2 * 6e9 * Real.sqrt 6.35) ∧ c / (2 * 6e9 * Real.sqrt 6.35) < 9.95e-3 := by
  have s1 : (2.519:ℝ) < Real.sqrt 6.35 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have s2 : Real.sqrt 6.35 < (2.5200:ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hp : 0 < 2 * 6e9 * Real.sqrt 6.35 := by positivity
  simp only [c]
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

theorem thermal_exponent : (14.39:ℝ) < h * 6e9 / (kB * 0.02) ∧ h * 6e9 / (kB * 0.02) < 14.41 := by
  simp only [h, kB]
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

axiom g0 : ℝ
axiom kappa0 : ℝ
axiom gamma0 : ℝ
noncomputable def gBar : Bar := pm 5.8 0.2
noncomputable def kBar : Bar := pm 0.8 0.1
noncomputable def γBar : Bar := pm 0.7 0.1
axiom g0_bar : gBar.mem g0
axiom kappa0_bar : kBar.mem kappa0
axiom gamma0_bar : γBar.mem gamma0

theorem strong_coupling_within_bars :
    kappa0 < g0 ∧ gamma0 < g0 ∧ 30 * (kappa0 * gamma0) < g0 ^ 2 := by
  have hg := g0_bar; have hk := kappa0_bar; have hγ := gamma0_bar
  simp only [gBar, kBar, γBar, pm, Bar.mem] at hg hk hγ
  obtain ⟨g1, g2⟩ := hg; obtain ⟨k1, k2⟩ := hk; obtain ⟨c1, c2⟩ := hγ
  refine ⟨by linarith, by linarith, ?_⟩
  nlinarith [mul_le_mul k2 c2 (by linarith) (by norm_num : (0:ℝ) ≤ 0.8 + 0.1)]

end WikiPhysics.CircuitQED
