import WikiPhysics.Basic

/-!
# Bond number (מספר בונד)

* **No experimental axiom.** The article uses material constants (surface tension and
  density of water and of mercury, `g = 9.81 m/s²`) as given inputs of worked examples;
  nothing in it is a measured quantity that the theory is supposed to reproduce.
* **Exact algebra and trigonometry.**
  - `bond_eq_sq_ratio`: `Bo = Δρ g L²/σ = (L/ℓ_c)²` with `ℓ_c² = σ/(Δρ g)`.
  - `bond_eq_weber_froude`: `Bo = We/Fr²` with `We = ρv²L/σ`, `Fr² = v²/(gL)`.
  - `jurin_eq`: Jurin's height `2σ/(ρ g r)` equals `2 ℓ_c²/r`.
  - `puddle_identity`: `1 − cos θ = 2 sin²(θ/2)`, which turns the puddle balance
    `ρ g h²/2 = σ(1 − cos θ)` into `h = 2 ℓ_c sin(θ/2)`.
  - `wave_speed_min`: `g/k + σk/ρ ≥ 2√(gσ/ρ)` for `k > 0` (AM–GM), with equality at
    `k = √(ρg/σ)`; `shallow_expansion`: the product `(1 + τx)(1 − x/3)` that gives the
    sign change of the dispersive term at `τ = 1/3`.
* **Numbers.** The capillary length of water (via `ℓ_c²`), the Bond numbers of the raindrop
  examples, Jurin's rise in a 0.5 mm tube, the Bretherton critical radius, the minimum
  speed of capillary–gravity waves (via `c⁴ = 4gσ/ρ`), the critical depth `√3 ℓ_c` (via its
  square), the capillary length of mercury, and the force ratio of the floating-insect example.
* **Not checked.** Bretherton's critical value 0.842 (a published numerical result, used as
  given), the numerical solutions of the Young–Laplace equation in the figure, and
  `sin 70° ≈ 0.9397` (used as a given number).
-/

namespace WikiPhysics.BondNumber

noncomputable section

/-! ## Definitions and identities -/

def bond (drho g L sigma : ℝ) : ℝ := drho * g * L ^ 2 / sigma
def lc2 (drho g sigma : ℝ) : ℝ := sigma / (drho * g)

theorem bond_eq_sq_ratio (drho g L sigma : ℝ) (hr : drho ≠ 0) (hg : g ≠ 0) (hs : sigma ≠ 0) :
    bond drho g L sigma = L ^ 2 / lc2 drho g sigma := by
  unfold bond lc2; field_simp

theorem bond_eq_weber_froude (rho g L sigma v : ℝ) (hg : g ≠ 0) (hL : L ≠ 0) (hs : sigma ≠ 0)
    (hv : v ≠ 0) :
    (rho * v ^ 2 * L / sigma) / (v ^ 2 / (g * L)) = bond rho g L sigma := by
  unfold bond; field_simp

theorem jurin_eq (rho g sigma r : ℝ) (hr : rho ≠ 0) (hg : g ≠ 0) (hrr : r ≠ 0) :
    2 * sigma / (rho * g * r) = 2 * lc2 rho g sigma / r := by
  unfold lc2; field_simp

theorem puddle_identity (θ : ℝ) : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
  have h1 := Real.cos_two_mul (θ / 2)
  rw [show 2 * (θ / 2) = θ by ring] at h1
  have h2 := Real.sin_sq_add_cos_sq (θ / 2)
  linarith

/-- Minimum of the squared phase speed of capillary–gravity waves. -/
theorem wave_speed_min (g sigma rho k : ℝ) (hg : 0 < g) (hs : 0 < sigma) (hr : 0 < rho)
    (hk : 0 < k) :
    2 * Real.sqrt (g * sigma / rho) ≤ g / k + sigma * k / rho := by
  have hq : 0 ≤ g * sigma / rho := by positivity
  have hsq := Real.sq_sqrt hq
  set q := Real.sqrt (g * sigma / rho) with hqdef
  have key : g / k + sigma * k / rho - 2 * q = (sigma * k - q * rho) ^ 2 / (rho * sigma * k) := by
    field_simp
    have : q ^ 2 * rho = g * sigma := by rw [hsq]; field_simp
    nlinarith [this]
  have : 0 ≤ (sigma * k - q * rho) ^ 2 / (rho * sigma * k) := by positivity
  linarith

theorem shallow_expansion (τ x : ℝ) :
    (1 + τ * x) * (1 - x / 3) = 1 + (τ - 1 / 3) * x - τ * x ^ 2 / 3 := by ring

/-! ## Numbers (SI units) -/

/-- Capillary length of water at 20 °C: σ = 0.0728 N/m, ρ = 998 kg/m³; ℓ_c between 2.72 and 2.73 mm. -/
theorem lc_water : (2.72e-3 : ℝ) ^ 2 < lc2 998 9.81 0.0728 ∧ lc2 998 9.81 0.0728 < (2.73e-3 : ℝ) ^ 2 := by
  unfold lc2; constructor <;> norm_num

theorem raindrops :
    0.134 < (1e-3 : ℝ) ^ 2 / lc2 998 9.81 0.0728 ∧ (1e-3 : ℝ) ^ 2 / lc2 998 9.81 0.0728 < 0.135 ∧
      2.15 < (4e-3 : ℝ) ^ 2 / lc2 998 9.81 0.0728 ∧ (4e-3 : ℝ) ^ 2 / lc2 998 9.81 0.0728 < 2.16 := by
  unfold lc2; refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-- Jurin's rise in a tube of radius 0.5 mm: about 29.7 mm. -/
theorem jurin_rise : 0.0297 < 2 * lc2 998 9.81 0.0728 / 5e-4 ∧ 2 * lc2 998 9.81 0.0728 / 5e-4 < 0.0298 := by
  unfold lc2; constructor <;> norm_num

/-- Bretherton: r_c² = 0.842 ℓ_c², r_c between 2.50 and 2.51 mm; a 2 mm tube has Bo ≈ 0.538. -/
theorem bretherton :
    (2.50e-3 : ℝ) ^ 2 < 0.842 * lc2 998 9.81 0.0728 ∧ 0.842 * lc2 998 9.81 0.0728 < (2.51e-3 : ℝ) ^ 2 ∧
      0.537 < (2e-3 : ℝ) ^ 2 / lc2 998 9.81 0.0728 ∧ (2e-3 : ℝ) ^ 2 / lc2 998 9.81 0.0728 < 0.539 := by
  unfold lc2; refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-- Minimum wave speed: c⁴ = 4gσ/ρ, so c between 0.231 and 0.232 m/s. -/
theorem cmin : (0.231 : ℝ) ^ 4 < 4 * 9.81 * 0.0728 / 998 ∧ (4 * 9.81 * 0.0728 / 998 : ℝ) < 0.232 ^ 4 := by
  constructor <;> norm_num

/-- Critical depth √3 ℓ_c of the shallow-water expansion: between 4.72 and 4.73 mm. -/
theorem critical_depth :
    (4.72e-3 : ℝ) ^ 2 < 3 * lc2 998 9.81 0.0728 ∧ 3 * lc2 998 9.81 0.0728 < (4.73e-3 : ℝ) ^ 2 := by
  unfold lc2; constructor <;> norm_num

/-- Mercury: σ = 0.485 N/m, ρ = 13534 kg/m³; ℓ_c between 1.91 and 1.92 mm. Puddle with
sin 70° = 0.9397: h between 3.59 and 3.60 mm. -/
theorem mercury :
    (1.91e-3 : ℝ) ^ 2 < lc2 13534 9.81 0.485 ∧ lc2 13534 9.81 0.485 < (1.92e-3 : ℝ) ^ 2 ∧
      (3.59e-3 : ℝ) ^ 2 < 4 * lc2 13534 9.81 0.485 * 0.9397 ^ 2 ∧
      4 * lc2 13534 9.81 0.485 * 0.9397 ^ 2 < (3.60e-3 : ℝ) ^ 2 := by
  unfold lc2; refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-- Floating insect (illustrative): weight of 10 mg against σ times 4 cm of contact line. -/
theorem insect : 0.033 < (1e-5 * 9.81 : ℝ) / (0.0728 * 0.04) ∧ (1e-5 * 9.81 : ℝ) / (0.0728 * 0.04) < 0.034 := by
  constructor <;> norm_num

end

end WikiPhysics.BondNumber
