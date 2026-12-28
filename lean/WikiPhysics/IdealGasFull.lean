import WikiPhysics.Basic

/-!
# Ideal gas — גז אידיאלי

* `gas_laws_combined`: Boyle's step followed by Charles's step gives P₁V₁/T₁ = P₂V₂/T₂.
* `wall_force`, `pressure_isotropic`: the kinetic derivation P V = (1/3) N m ⟨v²⟩ for isotropic averages.
* `pressure_from_free_energy`: −∂F/∂V = N k T / V for F = −N k T [ln(V/(N λ³)) + 1].
* `adiabat`: T V^{γ−1} is constant (derivative of ln T + (γ−1) ln V vanishes when C dT = −(γ−1) C T dV/V).
* `boyle_temperature`: the van der Waals coefficient B = b − a/(R T) vanishes at T = a/(R b).
* `quantum_correction`: 2^{−3/2} − 2^{−5/2} = 2^{−5/2}, the coefficient of the first quantum correction.
* `molar_volume`, `tyre`, `air_density`: numbers of the article.

**Experimental axioms** (both with published standard uncertainties):
* k from the speed of sound in helium-4, 1.38064878(83)e−23 J/K (Pitre et al., Metrologia 54 (2017) 856). `kB_SI_within_error_bar`: the value fixed in
  the SI in 2019 lies inside the bar. This measurement was one of the inputs of the adjustment, so the agreement is a consistency check and not independent evidence.
* B(273.15 K) of helium-4, 11.9258(15) cm³/mol (experimental value quoted in Phys. Rev. A 102 (2020) 042810). `helium_not_exactly_ideal`: at 1 bar the first correction
  B P/(R T) lies between 0.0525 % and 0.0526 %, so helium is not exactly ideal.

**Not checked:** the statistical-mechanics limit, the convergence of the virial series, Bose–Einstein condensation, the van der Waals constants (textbook values).
-/

namespace WikiPhysics.IdealGasFull

noncomputable section

theorem gas_laws_combined (P1 V1 T1 P2 V2 T2 V' : ℝ) (hT1 : T1 ≠ 0) (hT2 : T2 ≠ 0) (boyle : P1 * V1 = P2 * V')
    (charles : V2 = V' * T2 / T1) : P1 * V1 / T1 = P2 * V2 / T2 := by
  rw [charles, boyle]
  first | (field_simp; done) | (field_simp; ring1)

theorem wall_force (m v L : ℝ) (hv : v ≠ 0) (hL : L ≠ 0) : (2 * m * v / (2 * L / v)) / L ^ 2 = m * v ^ 2 / L ^ 3 := by
  first | (field_simp; done) | (field_simp; ring1)

theorem pressure_isotropic (P V N m x y z s : ℝ) (h : P * V = N * m * x) (hxy : x = y) (hyz : y = z) (hs : s = x + y + z) :
    P * V = 1 / 3 * (N * m * s) := by
  rw [h, hs, ← hyz, ← hxy]; ring

theorem temperature_meaning (N m s k T : ℝ) (hN : N ≠ 0) (h : N * k * T = 1 / 3 * (N * m * s)) :
    1 / 2 * m * s = 3 / 2 * k * T := by
  have : N * (k * T - 1 / 3 * (m * s)) = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with h1 | h1
  · exact absurd h1 hN
  · linarith

theorem pressure_from_free_energy (N k T l V : ℝ) (hN : 0 < N) (hl : 0 < l) (hV : 0 < V) :
    HasDerivAt (fun v : ℝ => -(-(N * k * T) * (Real.log (v / (N * l)) + 1))) (N * k * T / V) V := by
  have h0 : V / (N * l) ≠ 0 := by positivity
  have h1 : HasDerivAt (fun v : ℝ => v / (N * l)) (1 / (N * l)) V := (hasDerivAt_id' V).div_const (N * l)
  have h2 := (((h1.log h0).add_const 1).const_mul (-(N * k * T))).neg
  convert h2 using 1
  have a := hN.ne'
  have b := hl.ne'
  have d := hV.ne'
  first | (field_simp; done) | (field_simp; ring1)

/-- along an adiabat C T′ = −(γ−1) C T V′/V, so ln T + (γ−1) ln V does not change -/
theorem adiabat (T V : ℝ → ℝ) (T' V' g t : ℝ) (hT : 0 < T t) (hV : 0 < V t) (h1 : HasDerivAt T T' t) (h2 : HasDerivAt V V' t)
    (h : T' = -(g - 1) * T t * V' / V t) : HasDerivAt (fun s => Real.log (T s) + (g - 1) * Real.log (V s)) 0 t := by
  have h3 := (h1.log hT.ne').add ((h2.log hV.ne').const_mul (g - 1))
  convert h3 using 1
  have a := hT.ne'
  have b := hV.ne'
  rw [h]
  first | (field_simp; done) | (field_simp; ring1)

theorem boyle_temperature (a b R : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hR : R ≠ 0) : b - a / (R * (a / (R * b))) = 0 := by
  first | (field_simp; done) | (field_simp; ring1) | (field_simp; simp)

/-- with s = √2: 1/(2 s) = 2^{−3/2} and 1/(4 s) = 2^{−5/2} -/
theorem quantum_correction : 1 / (2 * Real.sqrt 2) - 1 / (4 * Real.sqrt 2) = 1 / (4 * Real.sqrt 2) := by
  have h : Real.sqrt 2 ≠ 0 := by positivity
  first | (field_simp; done) | (field_simp; ring1) | (field_simp; norm_num)

theorem molar_volume : (0.02271 : ℝ) < R * 273.15 / 1e5 ∧ R * 273.15 / 1e5 < (0.022711 : ℝ) := by
  unfold R kB NA; constructor <;> norm_num

theorem tyre : (3.58 : ℝ) < 3.2 * 323.15 / 288.15 ∧ (3.2 * 323.15 / 288.15 : ℝ) < 3.59 := by
  constructor <;> norm_num

theorem air_density : |101325 * 0.02896 / (R * 293.15) - (1.204 : ℝ)| < 0.001 := by
  unfold R kB NA; rw [abs_lt]; constructor <;> norm_num

axiom k_acoustic : ℝ
/-- J/K, published standard uncertainty -/
axiom k_acoustic_bar : (pm 1.38064878e-23 0.00000083e-23).mem k_acoustic

theorem kB_SI_within_error_bar : (pm 1.38064878e-23 0.00000083e-23).mem kB := by
  unfold kB; constructor <;> norm_num

axiom B_He : ℝ
/-- m³/mol at 273.15 K, published standard uncertainty -/
axiom B_He_bar : (pm 11.9258e-6 0.0015e-6).mem B_He

theorem helium_not_exactly_ideal :
    (0.000525 : ℝ) < B_He * 1e5 / (R * 273.15) ∧ B_He * 1e5 / (R * 273.15) < (0.000526 : ℝ) := by
  obtain ⟨a, b⟩ := B_He_bar
  have hp : (0 : ℝ) < R * 273.15 := by unfold R kB NA; norm_num
  have h1 : (0.000525 : ℝ) * (R * 273.15) < 11.9243e-6 * 1e5 := by unfold R kB NA; norm_num
  have h2 : (11.9273e-6 : ℝ) * 1e5 < 0.000526 * (R * 273.15) := by unfold R kB NA; norm_num
  have a' : (11.9243e-6 : ℝ) ≤ B_He := le_trans (by norm_num) a
  have b' : B_He ≤ (11.9273e-6 : ℝ) := le_trans b (by norm_num)
  constructor
  · rw [lt_div_iff₀ hp]; linarith
  · rw [div_lt_iff₀ hp]; linarith

end

end WikiPhysics.IdealGasFull
