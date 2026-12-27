import WikiPhysics.Basic

/-!
# Rigid rotor (רוטור קשיח)

Checks of the derivations and worked examples of the article.

* **Reduced mass**: `m₁r₁² + m₂r₂² = μ r²` with `r₁ = m₂r/(m₁+m₂)`, `r₂ = m₁r/(m₁+m₂)`.
* **Hamiltonian**: with `p_θ = I θ̇`, `p_φ = I sin²θ φ̇`, `(p_θ² + p_φ²/sin²θ)/(2I)` equals the kinetic
  energy `(I/2)(θ̇² + sin²θ φ̇²)`.
* **Legendre check**: `d/dx[(1-x²)·6x] = 6 - 18x² = -6(3x²-1)` (so `λ = 6 = 2·3` for `Y₂⁰`),
  and `d/dx[(1-x²)·1] = -2x` (so `λ = 2` for `Y₁⁰`); the recursion gives `a₂ = 3`, `a₄ = 0`.
* **Spectrum**: `E_{J+1} - E_J = 2B(J+1)`; line positions 21.18, 42.36, 63.54 (as `2B(J+1)` with
  `B = 10.59`).
* **HCl**: `B̃ = h/(8π² c I)` with `I = μ r²`, `r = 127.46 pm` lies in `(10.55, 10.65) cm⁻¹`.
* **Population maximum**: the derivative of `(2J+1)e^{-bJ(J+1)}` is `(2 - b(2J+1)²) e^{-bJ(J+1)}`
  (a `HasDerivAt` proof). For HCl at 300 K (`k_BT/hc ∈ (208.5, 208.6)` cm⁻¹) the zero lies
  between `J = 2.6` and `J = 2.7`; `q ≈ k_BT/B ∈ (19.6, 19.8)`.
* **Centrifugal distortion**: at the optimum stretch `δ = L²/(μ k r³)` the energy is
  `L²/(2μr²) - L⁴/(2μ²kr⁶)` (to first order in `δ`, as in the article), and
  `4B³/(ħω)² = ħ⁴/(2I³ω²)` when `B = ħ²/(2I)`; `4·10.59³/2991² ∈ (5.2, 5.4)·10⁻⁴`.
* **Symmetric top example**: `6 + 4·1² = 10`, `6 + 4·2² = 22`.

Inputs that are rounded values quoted from memory (not derived): the atomic masses of H, ³⁵Cl,
¹²C, ¹⁶O, the atomic mass unit, the bond lengths `r_e(HCl) = 127.46 pm`, `r_e(CO) = 112.83 pm`, and
`ω̃(HCl) = 2991 cm⁻¹`.

**Experimental axiom**: the ¹²C¹⁶O `J = 0 → 1` line, `115.2712018 GHz`, with a bar of `± 100 kHz`
that is *ours* (much looser than the published precision; value quoted from memory).
* `CO_r0_from_line`: every frequency in the bar gives, through `r² = h/(4π²μν)`, a bond length
  between 113.0 and 113.2 pm (the vibrationally averaged `r₀`).
* `CO_re_outside_error_bar`: the rigid-rotor prediction from the *equilibrium* length `r_e` lies
  outside the bar (by more than 0.4 GHz), but within 1 % of it, as the article says.
-/

namespace WikiPhysics.RigidRotor

open WikiPhysics

noncomputable section

/-! ## Mechanics -/

theorem reduced_mass_inertia (m₁ m₂ r : ℝ) (h₁ : 0 < m₁) (h₂ : 0 < m₂) :
    m₁ * (m₂ * r / (m₁ + m₂)) ^ 2 + m₂ * (m₁ * r / (m₁ + m₂)) ^ 2
      = m₁ * m₂ / (m₁ + m₂) * r ^ 2 := by
  have h : m₁ + m₂ ≠ 0 := by positivity
  first | (field_simp; ring) | field_simp | ring

theorem hamiltonian (I s a b : ℝ) (hI : I ≠ 0) (hs : s ≠ 0) :
    ((I * a) ^ 2 + (I * s ^ 2 * b) ^ 2 / s ^ 2) / (2 * I) = I / 2 * (a ^ 2 + s ^ 2 * b ^ 2) := by
  first | (field_simp; ring) | field_simp | ring

/-! ## Legendre equation checks -/

theorem legendre_Y20 (x : ℝ) :
    HasDerivAt (fun y : ℝ => (1 - y ^ 2) * (6 * y)) (-6 * (3 * x ^ 2 - 1)) x := by
  have h1 : HasDerivAt (fun y : ℝ => 1 - y ^ 2) (-(2 * x)) x := by
    simpa using (hasDerivAt_pow 2 x).const_sub 1
  have h2 : HasDerivAt (fun y : ℝ => 6 * y) 6 x := by
    simpa using (hasDerivAt_id x).const_mul 6
  convert h1.mul h2 using 1
  ring

theorem legendre_Y20_eigen (x : ℝ) : -6 * (3 * x ^ 2 - 1) + 6 * (3 * x ^ 2 - 1) = 0 := by ring

theorem legendre_Y10 (x : ℝ) :
    HasDerivAt (fun y : ℝ => (1 - y ^ 2) * 1) (-2 * x) x := by
  have h1 : HasDerivAt (fun y : ℝ => 1 - y ^ 2) (-(2 * x)) x := by
    simpa using (hasDerivAt_pow 2 x).const_sub 1
  convert h1.mul_const 1 using 1
  ring

/-- Recursion `a_{k+2} = (k(k+1) - λ)/((k+1)(k+2)) a_k` with `λ = 6`, `a₀ = -1`. -/
theorem recursion_values :
    ((0 : ℝ) * 1 - 6) / (1 * 2) * (-1) = 3 ∧ ((2 : ℝ) * 3 - 6) / (3 * 4) * 3 = 0 := by
  constructor <;> norm_num

/-! ## Levels and lines -/

theorem level_gap (B J : ℝ) : B * ((J + 1) * (J + 2)) - B * (J * (J + 1)) = 2 * B * (J + 1) := by
  ring

theorem level_gap_down (B J : ℝ) : B * (J * (J + 1)) - B * ((J - 1) * J) = 2 * B * J := by ring

theorem HCl_lines : 2 * (10.59 : ℝ) * 1 = 21.18 ∧ 2 * (10.59 : ℝ) * 2 = 42.36 ∧
    2 * (10.59 : ℝ) * 3 = 63.54 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

/-- Atomic mass unit (rounded CODATA value; input). -/
def u : ℝ := 1.66053906660e-27

def muHCl : ℝ := 1.00783 * 34.96885 / (1.00783 + 34.96885) * u
def IHCl : ℝ := muHCl * (127.46e-12) ^ 2

/-- Rotational constant in cm⁻¹: `h/(8π² (100 c) I)`. -/
def Btilde (I : ℝ) : ℝ := h / (8 * Real.pi ^ 2 * (100 * c) * I)

theorem HCl_B : 10.55 < Btilde IHCl ∧ Btilde IHCl < 10.65 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have l1 : (3.1415 : ℝ) ^ 2 < Real.pi ^ 2 := by gcongr
  have l2 : Real.pi ^ 2 < (3.1416 : ℝ) ^ 2 := by gcongr
  unfold Btilde IHCl muHCl u h c
  constructor
  · rw [lt_div_iff₀ (by positivity)]; norm_num; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; norm_num; nlinarith

/-! ## Thermal population -/

theorem population_deriv (b J : ℝ) :
    HasDerivAt (fun y : ℝ => (2 * y + 1) * Real.exp (-b * (y * (y + 1))))
      ((2 - b * (2 * J + 1) ^ 2) * Real.exp (-b * (J * (J + 1)))) J := by
  have h1 : HasDerivAt (fun y : ℝ => 2 * y + 1) 2 J := by
    simpa using ((hasDerivAt_id J).const_mul 2).add_const 1
  have h2 : HasDerivAt (fun y : ℝ => -b * (y * (y + 1))) (-b * (1 * (J + 1) + J * 1)) J :=
    ((hasDerivAt_id J).mul ((hasDerivAt_id J).add_const 1)).const_mul (-b)
  convert h1.mul h2.exp using 1
  ring

def kT300 : ℝ := kB * 300 / (h * (100 * c))

theorem kT300_bounds : 208.5 < kT300 ∧ kT300 < 208.6 := by
  unfold kT300 kB h c; constructor <;> norm_num

/-- The maximum `(2J+1)² = 2 k_BT/B` lies between `J = 2.6` and `J = 2.7` for HCl. -/
theorem HCl_Jmax : (2 * 2.6 + 1 : ℝ) ^ 2 < 2 * kT300 / 10.59 ∧ 2 * kT300 / 10.59 < (2 * 2.7 + 1 : ℝ) ^ 2 := by
  obtain ⟨a, b⟩ := kT300_bounds
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith

theorem HCl_q : 19.6 < kT300 / 10.59 ∧ kT300 / 10.59 < 19.8 := by
  obtain ⟨a, b⟩ := kT300_bounds
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith

/-! ## Centrifugal distortion -/

theorem distortion_energy (L μ k r : ℝ) (hμ : μ ≠ 0) (hk : k ≠ 0) (hr : r ≠ 0) :
    L ^ 2 / (2 * μ * r ^ 2) * (1 - 2 * (L ^ 2 / (μ * k * r ^ 3)) / r)
      + 1 / 2 * k * (L ^ 2 / (μ * k * r ^ 3)) ^ 2
      = L ^ 2 / (2 * μ * r ^ 2) - L ^ 4 / (2 * μ ^ 2 * k * r ^ 6) := by
  first | (field_simp; ring) | field_simp | ring

/-- The optimum: derivative of the quadratic in `δ` vanishes at `δ = L²/(μ k r³)`. -/
theorem distortion_optimum (L μ k r : ℝ) (hμ : μ ≠ 0) (hk : k ≠ 0) (hr : r ≠ 0) :
    -(L ^ 2 / (μ * r ^ 3)) + k * (L ^ 2 / (μ * k * r ^ 3)) = 0 := by
  first | (field_simp; ring) | field_simp | ring

theorem distortion_D (ħ I ω : ℝ) (hħ : ħ ≠ 0) (hI : I ≠ 0) (hω : ω ≠ 0) :
    4 * (ħ ^ 2 / (2 * I)) ^ 3 / (ħ * ω) ^ 2 = ħ ^ 4 / (2 * I ^ 3 * ω ^ 2) := by
  first | (field_simp; ring) | field_simp | ring

theorem HCl_D : 5.2e-4 < 4 * (10.59 : ℝ) ^ 3 / 2991 ^ 2 ∧ 4 * (10.59 : ℝ) ^ 3 / 2991 ^ 2 < 5.4e-4 := by
  constructor <;> norm_num

/-! ## Symmetric top example (`A = 5`, `B = 1`, `J = 2`) -/

theorem symtop : (1 : ℝ) * (2 * 3) + (5 - 1) * 1 ^ 2 = 10 ∧ (1 : ℝ) * (2 * 3) + (5 - 1) * 2 ^ 2 = 22
    ∧ 2 * (1 : ℝ) * 3 = 6 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

/-! ## Carbon monoxide -/

def muCO : ℝ := 12 * 15.9949 / (12 + 15.9949) * u

/-- Rigid-rotor `J = 0 → 1` frequency `h/(4π² μ r²)`. -/
def nu01 (r : ℝ) : ℝ := h / (4 * Real.pi ^ 2 * muCO * r ^ 2)

/-- `r²` inferred from a measured line. -/
def rsq (ν : ℝ) : ℝ := h / (4 * Real.pi ^ 2 * muCO * ν)

/-- Measured ¹²C¹⁶O `J = 0 → 1` frequency, Hz. -/
axiom nuCO : ℝ
/-- `115.2712018 GHz ± 100 kHz`; the bar is ours (value quoted from memory). -/
axiom nuCO_bar : 115.2711018e9 ≤ nuCO ∧ nuCO ≤ 115.2713018e9

theorem CO_r0_from_line : (113.0e-12 : ℝ) ^ 2 < rsq nuCO ∧ rsq nuCO < (113.2e-12 : ℝ) ^ 2 := by
  obtain ⟨b1, b2⟩ := nuCO_bar
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have l1 : (3.1415 : ℝ) ^ 2 < Real.pi ^ 2 := by gcongr
  have l2 : Real.pi ^ 2 < (3.1416 : ℝ) ^ 2 := by gcongr
  have hν : 0 < nuCO := by linarith
  unfold rsq muCO u h
  have hd : 0 < 4 * Real.pi ^ 2 * (12 * 15.9949 / (12 + 15.9949) * 1.66053906660e-27) * nuCO :=
    mul_pos (by positivity) hν
  constructor
  · rw [lt_div_iff₀ hd]
    nlinarith [mul_lt_mul_of_pos_right l2 hν]
  · rw [div_lt_iff₀ hd]
    nlinarith [mul_lt_mul_of_pos_right l1 hν]

theorem CO_re_prediction : 115.7e9 < nu01 112.83e-12 ∧ nu01 112.83e-12 < 115.9e9 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have l1 : (3.1415 : ℝ) ^ 2 < Real.pi ^ 2 := by gcongr
  have l2 : Real.pi ^ 2 < (3.1416 : ℝ) ^ 2 := by gcongr
  unfold nu01 muCO u h
  constructor
  · rw [lt_div_iff₀ (by positivity)]; norm_num; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; norm_num; nlinarith

theorem CO_re_outside_error_bar :
    nuCO + 0.4e9 < nu01 112.83e-12 ∧ nu01 112.83e-12 < 1.01 * nuCO := by
  obtain ⟨b1, b2⟩ := nuCO_bar
  obtain ⟨p1, p2⟩ := CO_re_prediction
  constructor <;> linarith

end

end WikiPhysics.RigidRotor
