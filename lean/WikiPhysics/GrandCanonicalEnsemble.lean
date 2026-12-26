import WikiPhysics.Basic

/-!
# Grand canonical ensemble (אנסמבל גרנד-קנוני)

**No experimental axiom.** The numbers are evaluations with exact SI constants and the mass of
helium-4 (`4.002602 u`, `1 u = 1.66053907e-27 kg`, from memory).

Exact derivations (with `x = e^{−(ε−μ)/kT}`, the Boltzmann factor of one orbital):
* `fermi_dirac`: an orbital with occupation 0 or 1 has `Ξ = 1 + x` and
  `⟨n⟩ = x/(1+x) = 1/(1/x + 1)`, i.e. `1/(e^{(ε−μ)/kT} + 1)`;
* `bose_einstein_series`: for `0 ≤ x < 1`, `∑ xⁿ = 1/(1−x)`;
  `bose_einstein_mean`: `x · d/dx ln Ξ = x/(1−x) = 1/(1/x − 1)` (from the derivative of
  `−ln(1−x)`);
* `fd_variance`: a 0/1 occupation with mean p has variance `p(1−p)`;
  `be_variance`: `x d/dx` of `x/(1−x)` is `x/(1−x)²`, which equals `n(1+n)` with `n = x/(1−x)`;
* `poisson_fluctuation`: for a classical ideal gas `ln Ξ = zQ`, so `⟨N⟩ = z ∂lnΞ/∂z = zQ` and
  `Var N = z ∂⟨N⟩/∂z = zQ = ⟨N⟩`;
* `langmuir`: with `z ∝ P`, a site that is empty or holds one molecule has
  `θ = zq/(1 + zq) = P/(P + P₀)` where `P₀ = P/(zq)`.

Numbers:
* `fd_at_kT`, `be_at_kT`: at `ε − μ = kT`, `1/(e+1) ∈ (0.2689, 0.2690)`, `1/(e−1) ∈ (0.5819, 0.5821)`;
* `thermal_wavelength_He`: `λ² = h²/(2π m kT)` for He at 300 K lies in (2.537, 2.539)×10⁻²¹ m²;
* `air_fluctuation`: `1/√N` for `N = 2.6867811e7` (1 µm³ of gas at 0 °C, 1 atm) lies in
  (1.92, 1.94)×10⁻⁴.
-/

namespace WikiPhysics.GrandCanonicalEnsemble

noncomputable section

theorem fermi_dirac (x : ℝ) (hx : 0 < x) : (0 * 1 + 1 * x) / (1 + x) = 1 / (1 / x + 1) := by
  have h1 : x ≠ 0 := hx.ne'
  have h2 : 1 + x ≠ 0 := by linarith
  first | (field_simp; ring) | field_simp

theorem bose_einstein_series (x : ℝ) (h0 : 0 ≤ x) (h1 : x < 1) :
    ∑' n : ℕ, x ^ n = 1 / (1 - x) := by
  rw [tsum_geometric_of_lt_one h0 h1, one_div]

theorem bose_einstein_mean (x : ℝ) (hx : 0 < x) (h1 : x < 1) :
    HasDerivAt (fun y => -Real.log (1 - y)) (1 / (1 - x)) x ∧ x * (1 / (1 - x)) = 1 / (1 / x - 1) := by
  have hne : (1 : ℝ) - x ≠ 0 := by linarith
  constructor
  · have h := ((hasDerivAt_id' x).const_sub 1).log hne
    have h2 := h.neg
    convert h2 using 1
    first | ring | skip
  · have hx0 : x ≠ 0 := hx.ne'
    have hd : 1 / x - 1 ≠ 0 := by
      have : 1 < 1 / x := by rw [lt_div_iff₀ hx]; linarith
      linarith
    first | (field_simp; ring) | field_simp

theorem fd_variance (p : ℝ) : (0 ^ 2 * (1 - p) + 1 ^ 2 * p) - (0 * (1 - p) + 1 * p) ^ 2 = p * (1 - p) := by
  ring

theorem be_variance (x : ℝ) (h1 : x < 1) :
    x / (1 - x) ^ 2 = (x / (1 - x)) * (1 + x / (1 - x)) := by
  have hne : (1 : ℝ) - x ≠ 0 := by linarith
  first | (field_simp; ring) | field_simp

theorem poisson_fluctuation (z Q : ℝ) :
    HasDerivAt (fun w => w * Q) Q z ∧ z * Q = z * Q := by
  constructor
  · simpa using (hasDerivAt_id' z).mul_const Q
  · rfl

theorem langmuir (z q P : ℝ) (hz : 0 < z) (hq : 0 < q) (hP : 0 < P) :
    z * q / (1 + z * q) = P / (P + P / (z * q)) := by
  have h1 : z * q ≠ 0 := by positivity
  have h2 : 1 + z * q ≠ 0 := by positivity
  have h3 : P + P / (z * q) ≠ 0 := by positivity
  have hP' : P ≠ 0 := hP.ne'
  first | (field_simp; ring) | field_simp

theorem fd_at_kT : (0.2689 : ℝ) < 1 / (Real.exp 1 + 1) ∧ 1 / (Real.exp 1 + 1) < 0.2690 := by
  have e1 := Real.exp_one_gt_d9
  have e2 := Real.exp_one_lt_d9
  have hp : 0 < Real.exp 1 + 1 := by positivity
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

theorem be_at_kT : (0.5819 : ℝ) < 1 / (Real.exp 1 - 1) ∧ 1 / (Real.exp 1 - 1) < 0.5821 := by
  have e1 := Real.exp_one_gt_d9
  have e2 := Real.exp_one_lt_d9
  have hp : 0 < Real.exp 1 - 1 := by linarith
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

theorem thermal_wavelength_He :
    (2.537e-21 : ℝ) < (6.62607015e-34) ^ 2 / (2 * Real.pi * (4.002602 * 1.66053907e-27) * (1.380649e-23 * 300)) ∧
    (6.62607015e-34 : ℝ) ^ 2 / (2 * Real.pi * (4.002602 * 1.66053907e-27) * (1.380649e-23 * 300)) < 2.539e-21 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hpos : (0 : ℝ) < 2 * Real.pi * (4.002602 * 1.66053907e-27) * (1.380649e-23 * 300) := by positivity
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

theorem air_fluctuation : (1.92e-4 : ℝ) < 1 / Real.sqrt 2.6867811e7 ∧ 1 / Real.sqrt 2.6867811e7 < 1.94e-4 := by
  have h1 : (5180 : ℝ) < Real.sqrt 2.6867811e7 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have h2 : Real.sqrt 2.6867811e7 < (5190 : ℝ) := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hp : 0 < Real.sqrt 2.6867811e7 := by linarith
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

end

end WikiPhysics.GrandCanonicalEnsemble
