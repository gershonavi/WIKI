import WikiPhysics.Basic

/-!
# The Boussinesq equation (משוואות בוסינסק (גלים))

* **Measured input (our bar).** Scott Russell (1844) reported that his "great wave of
  translation" moved at "some eight or nine miles an hour". We read this as the interval
  `[3.576, 4.024] m/s` (8 and 9 mph, 1 mph = 0.44704 m/s exactly). The bar is Russell's stated
  range, i.e. **ours**, not a published uncertainty. The canal depth `h = 1.0 m` and the wave height
  `a = 0.38 m` (about 1¼ ft) are **assumed approximate inputs**, not measurements we can cite.
* **Within / outside.** The solitary-wave speed of the Boussinesq equation, `c = √(g(h + a))`, lies
  in (3.67, 3.68) m/s, inside the bar (`russell_within_error_bar`); the linear long-wave speed
  `√(gh) ≈ 3.13 m/s` lies outside it (`linear_speed_outside_error_bar`), given the assumed depth.
* **Exact algebra.** The dispersion relations of the "bad" (`ω² = c₀²k²(1 − k²h²/3)`) and "good"
  (`ω²(1 + k²h²/3) = c₀²k²`) forms; the bounded frequency `ω² < 3c₀²/h²` of the good form; the
  identity `(sech²)'' = 4κ²S − 6κ²S²` from `T² = 1 − S`; the solitary wave
  `a sech²(κ(x − ct))` with `κ² = 3a/(4h³)`, `c² = g(h + a)` solving the twice-integrated bad
  equation, and with `κ² = 3c₀²a/(4h³c²)` the good one, at the same speed; the lattice identity
  `u(x+ℓ) + u(x−ℓ) − 2u(x) = ℓ²u'' + ℓ⁴u''''/12` for quartic `u`; and the scaling
  `L = h/√3`, `A = 2h/3` to the normalised form.
* **Arithmetic.** The instability growth rate at `kh = 3`, `h = 1 m` (`σ ≈ 13.29 s⁻¹`).
* **Not checked.** The derivation of the Boussinesq equation from the Euler equations, the
  derivatives of sech, integrability and the two-soliton solution.
-/

namespace WikiPhysics.BoussinesqWaveEquation
open WikiPhysics

noncomputable section

/-! ## Dispersion relations -/

/-- Bad Boussinesq: −ω² + c₀²k² − c₀²(h²/3)k⁴ = 0 gives ω² = c₀²k²(1 − k²h²/3). -/
theorem dispersion_bad (ω c0 k h : ℝ) (hE : -ω ^ 2 + c0 ^ 2 * k ^ 2 - c0 ^ 2 * (h ^ 2 / 3) * k ^ 4 = 0) :
    ω ^ 2 = c0 ^ 2 * k ^ 2 * (1 - k ^ 2 * h ^ 2 / 3) := by
  first | linear_combination -1 * hE | linarith

/-- Good Boussinesq: −ω² + c₀²k² − (h²/3)k²ω² = 0 gives ω²(1 + k²h²/3) = c₀²k². -/
theorem dispersion_good (ω c0 k h : ℝ) (hE : -ω ^ 2 + c0 ^ 2 * k ^ 2 - h ^ 2 / 3 * k ^ 2 * ω ^ 2 = 0) :
    ω ^ 2 * (1 + k ^ 2 * h ^ 2 / 3) = c0 ^ 2 * k ^ 2 := by
  first | linear_combination -1 * hE | linarith

/-- The good form has a bounded frequency: ω² < 3c₀²/h². -/
theorem good_bounded (c0 k h : ℝ) (hc : 0 < c0) (hh : 0 < h) :
    c0 ^ 2 * k ^ 2 / (1 + k ^ 2 * h ^ 2 / 3) < 3 * c0 ^ 2 / h ^ 2 := by
  have hd : 0 < 1 + k ^ 2 * h ^ 2 / 3 := by positivity
  have hh2 : 0 < h ^ 2 := by positivity
  have hc2 := pow_pos hc 2
  rw [div_lt_div_iff₀ hd hh2]
  nlinarith

/-- Growth rate of the bad form at h = 1 m, k = 3 m⁻¹, g = 9.81: σ² = g k² (k²h²/3 − 1). -/
theorem growth_rate : (13.28 : ℝ) < Real.sqrt (9.81 * 3 ^ 2 * (3 ^ 2 * 1 ^ 2 / 3 - 1)) ∧
    Real.sqrt (9.81 * 3 ^ 2 * (3 ^ 2 * 1 ^ 2 / 3 - 1)) < 13.30 := by
  constructor
  · have h1 : Real.sqrt (13.28 ^ 2) < Real.sqrt (9.81 * 3 ^ 2 * (3 ^ 2 * 1 ^ 2 / 3 - 1)) :=
      Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rwa [Real.sqrt_sq (by norm_num)] at h1
  · have h1 : Real.sqrt (9.81 * 3 ^ 2 * (3 ^ 2 * 1 ^ 2 / 3 - 1)) < Real.sqrt (13.30 ^ 2) :=
      Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rwa [Real.sqrt_sq (by norm_num)] at h1

/-! ## The solitary wave -/

/-- With S = sech²(κξ) and T = tanh(κξ), T² = 1 − S turns 4κ²ST² − 2κ²S² into 4κ²S − 6κ²S². -/
theorem sech_sq_second (κ S T : ℝ) (hT : T ^ 2 = 1 - S) :
    4 * κ ^ 2 * S * T ^ 2 - 2 * κ ^ 2 * S ^ 2 = 4 * κ ^ 2 * S - 6 * κ ^ 2 * S ^ 2 := by
  rw [hT]; ring

/-- Bad Boussinesq, twice integrated: (c² − c₀²) f = c₀² ((3/(2h)) f² + (h²/3) f'').
With f = a S, f'' = a(4κ²S − 6κ²S²), κ² = 3a/(4h³) and c² = c₀²(1 + a/h) every power of S cancels. -/
theorem soliton_bad (a h c0 S : ℝ) (hh : h ≠ 0) :
    (c0 ^ 2 * (1 + a / h) - c0 ^ 2) * (a * S)
      - c0 ^ 2 * (3 / (2 * h) * (a * S) ^ 2
          + h ^ 2 / 3 * (a * (4 * (3 * a / (4 * h ^ 3)) * S - 6 * (3 * a / (4 * h ^ 3)) * S ^ 2))) = 0 := by
  first | (field_simp; ring) | field_simp

/-- Good Boussinesq, twice integrated: (c² − c₀²) f = (3c₀²/(2h)) f² + (h²c²/3) f''.
With c² = c₀²(h + a)/h and κ² = 3c₀²a/(4h³c²) = 3a/(4h²(h + a)) the same profile solves it. -/
theorem soliton_good (a h c0 S : ℝ) (hh : h ≠ 0) (hha : h + a ≠ 0) :
    (c0 ^ 2 * (h + a) / h - c0 ^ 2) * (a * S) - (3 * c0 ^ 2 / (2 * h) * (a * S) ^ 2
        + h ^ 2 * (c0 ^ 2 * (h + a) / h) / 3 *
          (a * (4 * (3 * a / (4 * h ^ 2 * (h + a))) * S - 6 * (3 * a / (4 * h ^ 2 * (h + a))) * S ^ 2))) = 0 := by
  first | (field_simp; ring) | field_simp

/-! ## Scott Russell's wave -/

/-- Russell's reported speed, m/s (our bar: 8 to 9 mph). -/
axiom vRussell : ℝ
axiom vRussell_bar : (⟨3.576, 4.024⟩ : Bar).mem vRussell

/-- Assumed depth and height, m; g in m/s². -/
def hCanal : ℝ := 1.0
def aWave : ℝ := 0.38
def gAcc : ℝ := 9.81

/-- Solitary-wave speed of the Boussinesq equation. -/
def cSol : ℝ := Real.sqrt (gAcc * (hCanal + aWave))
/-- Linear long-wave speed. -/
def cLin : ℝ := Real.sqrt (gAcc * hCanal)

theorem cSol_bounds : (3.67 : ℝ) < cSol ∧ cSol < 3.68 := by
  unfold cSol gAcc hCanal aWave
  constructor
  · have h1 : Real.sqrt (3.67 ^ 2) < Real.sqrt (9.81 * (1.0 + 0.38)) :=
      Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rwa [Real.sqrt_sq (by norm_num)] at h1
  · have h1 : Real.sqrt (9.81 * (1.0 + 0.38)) < Real.sqrt (3.68 ^ 2) :=
      Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rwa [Real.sqrt_sq (by norm_num)] at h1

theorem cLin_bounds : (3.13 : ℝ) < cLin ∧ cLin < 3.14 := by
  unfold cLin gAcc hCanal
  constructor
  · have h1 : Real.sqrt (3.13 ^ 2) < Real.sqrt (9.81 * 1.0) :=
      Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rwa [Real.sqrt_sq (by norm_num)] at h1
  · have h1 : Real.sqrt (9.81 * 1.0) < Real.sqrt (3.14 ^ 2) :=
      Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rwa [Real.sqrt_sq (by norm_num)] at h1

theorem russell_within_error_bar : (⟨3.576, 4.024⟩ : Bar).mem cSol := by
  have := cSol_bounds
  show 3.576 ≤ cSol ∧ cSol ≤ 4.024
  constructor <;> linarith [this.1, this.2]

theorem linear_speed_outside_error_bar : ¬ (⟨3.576, 4.024⟩ : Bar).mem cLin := by
  have := cLin_bounds
  intro h
  have h1 : 3.576 ≤ cLin := h.1
  linarith [this.2]

/-- 8 and 9 miles per hour in m/s. -/
theorem mph : (3.576 : ℝ) < 8 * 0.44704 ∧ (9 : ℝ) * 0.44704 < 4.024 := by
  constructor <;> norm_num

/-! ## The lattice (Fermi–Pasta–Ulam) identity -/

/-- For a quartic u(x) = c₀ + c₁x + c₂x² + c₃x³ + c₄x⁴ the second difference is exactly
ℓ²u'' + (ℓ⁴/12)u''''. -/
def quart (k0 k1 k2 k3 k4 y : ℝ) : ℝ := k0 + k1 * y + k2 * y ^ 2 + k3 * y ^ 3 + k4 * y ^ 4

theorem second_difference (k0 k1 k2 k3 k4 x l : ℝ) :
    quart k0 k1 k2 k3 k4 (x + l) + quart k0 k1 k2 k3 k4 (x - l) - 2 * quart k0 k1 k2 k3 k4 x
      = l ^ 2 * (2 * k2 + 6 * k3 * x + 12 * k4 * x ^ 2) + l ^ 4 / 12 * (24 * k4) := by
  unfold quart
  ring

/-- Lattice dispersion at qℓ = 1 in the Boussinesq approximation: 1 − 1/12. -/
theorem lattice_coefficient : (1 : ℝ) - 1 / 12 = 11 / 12 := by norm_num

/-! ## Scaling to the normalised form u_tt − u_xx − (u²)_xx − u_xxxx = 0 -/

theorem scaling (h : ℝ) (hh : 0 < h) :
    h ^ 2 / (3 * (h / Real.sqrt 3) ^ 2) = 1 ∧ 3 * (2 * h / 3) / (2 * h) = 1 := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs0 : Real.sqrt 3 ≠ 0 := by positivity
  have hh0 : h ≠ 0 := hh.ne'
  constructor
  · rw [div_pow, hs]
    first | (field_simp; ring) | field_simp
  · first | (field_simp; ring) | field_simp

end

end WikiPhysics.BoussinesqWaveEquation
