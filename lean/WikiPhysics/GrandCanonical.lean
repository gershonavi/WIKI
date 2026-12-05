import WikiPhysics.Basic

/-!
# Grand canonical ensemble

Checks for the Hebrew article "הצבר הגרנד-קנוני":

* the reservoir argument: expanding `S_R(E₀ − E, N₀ − N)` to first order with `∂S/∂E = 1/T`,
  `∂S/∂N = −μ/T` gives `S_R/k = const − (E − μN)/kT`;
* one fermionic orbital: `⟨N⟩ = x/(1 + x) = 1/(e^{(ε−μ)/kT} + 1)` and `kT ∂⟨N⟩/∂μ = n(1 − n)`;
* one bosonic orbital: the geometric series `Σ xⁿ = 1/(1 − x)` and `⟨N⟩ = x/(1 − x) = 1/(1/x − 1)`;
* classical orbital: `Ω = −kT e^{(μ−ε)/kT}` (a genuine derivative) gives `⟨N⟩ = e^{(μ−ε)/kT}`;
  `N(μ) = C e^{μ/kT}` has `kT ∂N/∂μ = N` — Poisson fluctuations;
* ideal gas: `Ω = −kT z V/λ³` gives `p V = ⟨N⟩ k T`;
* 1 µm³ of air at 20 °C holds 2.4–2.6 × 10⁷ molecules, relative fluctuation ≈ 2 × 10⁻⁴;
* caesium on tungsten at 1500 K: `(W − IE)/kT > 5`, so `e^{(W−IE)/kT} > 148`;
* phosphorus in silicon: 45 meV is 1.7–1.8 kT at 300 K.
-/

namespace WikiPhysics.GrandCanonical

open WikiPhysics

/-! ## Derivation from a reservoir -/

/-- First-order expansion of the reservoir entropy, divided by `k`: the `E` and `N` dependence is
`−(E − μN)/(kT)`. -/
theorem reservoir_expansion (S0 E N T μ k : ℝ) (hT : T ≠ 0) (hk : k ≠ 0) :
    (S0 - E * (1 / T) - N * (-μ / T)) / k = S0 / k - (E - μ * N) / (k * T) := by
  field_simp <;> ring

/-! ## Fermions -/

/-- `x/(1+x) = 1/(1/x + 1)`: with `x = e^{(μ−ε)/kT}` this is Fermi–Dirac. -/
theorem fermi_dirac (x : ℝ) (hx : 0 < x) : x / (1 + x) = 1 / (1 / x + 1) := by
  field_simp <;> ring

/-- `e^a/(e^a + 1)² = n (1 − n)` with `n = 1/(e^a + 1)`: the fermionic variance. -/
theorem fermi_variance (a : ℝ) :
    Real.exp a / (Real.exp a + 1) ^ 2 = (1 / (Real.exp a + 1)) * (1 - 1 / (Real.exp a + 1)) := by
  have h : Real.exp a + 1 ≠ 0 := by positivity
  field_simp <;> ring

/-! ## Bosons -/

/-- The bosonic orbital sum is a geometric series. -/
theorem bose_series (x : ℝ) (h0 : 0 ≤ x) (h1 : x < 1) : ∑' n : ℕ, x ^ n = (1 - x)⁻¹ :=
  tsum_geometric_of_lt_one h0 h1

/-- `x/(1 − x) = 1/(1/x − 1)`: Bose–Einstein. -/
theorem bose_einstein (x : ℝ) (hx : 0 < x) (h1 : x < 1) : x / (1 - x) = 1 / (1 / x - 1) := by
  have : 1 - x ≠ 0 := by linarith
  field_simp

/-! ## Classical particles -/

/-- `Ω(μ) = −kT e^{(μ−ε)/kT}` has `−∂Ω/∂μ = e^{(μ−ε)/kT}`: Maxwell–Boltzmann. -/
theorem classical_orbital (kT ε μ : ℝ) (hk : kT ≠ 0) :
    HasDerivAt (fun μ => -kT * Real.exp ((μ - ε) / kT)) (-Real.exp ((μ - ε) / kT)) μ := by
  have h1 : HasDerivAt (fun μ => (μ - ε) / kT) (1 / kT) μ :=
    ((hasDerivAt_id' μ).sub_const ε).div_const kT
  have := (h1.exp).const_mul (-kT)
  exact this.congr_deriv (by field_simp)

/-- `N(μ) = C e^{μ/kT}`: `kT ∂N/∂μ = N`, so the variance equals the mean (Poisson). -/
theorem poisson_variance (C kT μ : ℝ) (hk : kT ≠ 0) :
    HasDerivAt (fun μ => C * Real.exp (μ / kT)) (C * Real.exp (μ / kT) / kT) μ := by
  have h1 : HasDerivAt (fun μ => μ / kT) (1 / kT) μ := (hasDerivAt_id' μ).div_const kT
  exact ((h1.exp).const_mul C).congr_deriv (by field_simp)

/-- Ideal gas: `Ω = −kT z V/λ³`, `⟨N⟩ = z V/λ³`, `p = −∂Ω/∂V = kT z/λ³`, hence `pV = ⟨N⟩kT`. -/
theorem ideal_gas_law (kT z V lam3 : ℝ) : (kT * z / lam3) * V = (z * V / lam3) * kT := by ring

/-! ## Numbers -/

/-- `N = pV/(kT)` for 1 µm³ of air at 101 325 Pa and 293.15 K. -/
theorem air_cube : 2.4e7 < 101325 * 1e-18 / (kB * 293.15) ∧ 101325 * 1e-18 / (kB * 293.15) < 2.6e7 := by
  unfold kB; norm_num

/-- `1/√N` for `N = 2.5 × 10⁷` is `2 × 10⁻⁴`. -/
theorem air_fluctuation : (1 / 2e-4 : ℝ) ^ 2 = 2.5e7 := by norm_num

/-- `kT` at 1500 K in eV, and `(4.55 − 3.894)/kT > 5`. -/
theorem cesium_exponent : 5 < (4.55 - 3.894) / (kB * 1500 / e) := by
  unfold kB e; norm_num

/-- `e⁵ > 2.718⁵ > 148`. -/
theorem exp_five : (148 : ℝ) < Real.exp 5 := by
  have h := Real.exp_one_gt_d9
  have h5 : Real.exp 5 = Real.exp 1 ^ 5 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h5]
  have : (2.7182818283 : ℝ) ^ 5 < Real.exp 1 ^ 5 :=
    pow_lt_pow_left₀ h (by norm_num) (by norm_num)
  nlinarith [this]

/-- Phosphorus donor in silicon: 45 meV over kT at 300 K is between 1.7 and 1.8. -/
theorem phosphorus : 1.7 < 0.045 / (kB * 300 / e) ∧ 0.045 / (kB * 300 / e) < 1.8 := by
  unfold kB e; norm_num

end WikiPhysics.GrandCanonical
