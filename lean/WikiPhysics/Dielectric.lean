import WikiPhysics.Basic

/-!
# Dielectric — דיאלקטרי

Exact checks of the derivations in the article:
* `clausius_mossotti`: if `χ = y (1 + χ/3)` (polarization `P = Nα E_loc` with the Lorentz local
  field `E_loc = E + P/(3ε₀)`, `χ = P/(ε₀E)`, `y = Nα/ε₀`), then `(ε_r − 1)/(ε_r + 2) = χ/(χ + 3) = y/3`;
* `cm_inverse`: conversely `ε_r = (1 + 2y')/(1 − y')` with `y' = y/3`;
* `debye_loss_max`: `x/(1 + x²) ≤ 1/2`, with equality at `x = ωτ = 1`;
* `cole_cole_circle`: `(ε' − (ε∞ + Δε/2))² + ε''² = (Δε/2)²` for `ε' = ε∞ + Δε/(1 + x²)`,
  `ε'' = Δε x/(1 + x²)`;
* numbers: `capacitor_mica` (ε_r = 6, A = 1 cm², d = 10 µm: C ∈ (531, 532) pF with
  ε₀ = 8.8541878188·10⁻¹² F/m as input), `water_245GHz` (x = 0.1273, Δε = 73.2: ε'' ∈ (9.16, 9.18),
  ε' ∈ (77.2, 77.3)).

**Experimental axiom (our bar).** The relative permittivity of argon at 20 °C and 1 atm,
`epsAr ∈ [1.000505, 1.000530]` (our bar around the handbook value 1.000517).
`argon_within_error_bar`: Clausius–Mossotti with the polarizability volume α' = 1.6419·10⁻³⁰ m³
(11.08 a.u., an input) and N = p/(k_B T) gives a value in the bar.
-/

namespace WikiPhysics.Dielectric

theorem clausius_mossotti (χ y : ℝ) (h : χ = y * (1 + χ / 3)) (h3 : χ + 3 ≠ 0) :
    ((1 + χ) - 1) / ((1 + χ) + 2) = y / 3 := by
  have e : (1 + χ) - 1 = χ := by ring
  have e2 : (1 + χ) + 2 = χ + 3 := by ring
  rw [e, e2, div_eq_div_iff h3 (by norm_num)]
  linarith

theorem cm_inverse (y : ℝ) (hy : 1 - y ≠ 0) (h2 : (1 + 2 * y) / (1 - y) + 2 ≠ 0) :
    ((1 + 2 * y) / (1 - y) - 1) / ((1 + 2 * y) / (1 - y) + 2) = y := by
  have e1 : (1 + 2 * y) / (1 - y) - 1 = 3 * y / (1 - y) := by
    first | (field_simp; ring) | field_simp
  have e2 : (1 + 2 * y) / (1 - y) + 2 = 3 / (1 - y) := by
    first | (field_simp; ring) | field_simp
  rw [e1, e2]
  first | (field_simp; ring) | field_simp

theorem debye_loss_max (x : ℝ) : x / (1 + x ^ 2) ≤ 1 / 2 := by
  have h : 0 < 1 + x ^ 2 := by positivity
  rw [div_le_iff₀ h]
  nlinarith [sq_nonneg (x - 1)]

theorem debye_loss_peak : (1 : ℝ) / (1 + 1 ^ 2) = 1 / 2 := by norm_num

theorem cole_cole_circle (einf de x : ℝ) :
    (einf + de / (1 + x ^ 2) - (einf + de / 2)) ^ 2 + (de * x / (1 + x ^ 2)) ^ 2 = (de / 2) ^ 2 := by
  have h : (1 + x ^ 2) ≠ 0 := by positivity
  first | (field_simp; ring) | field_simp

def eps0 : ℝ := 8.8541878188e-12

theorem capacitor_mica : (531e-12 : ℝ) < 6 * eps0 * 1e-4 / 1e-5 ∧ 6 * eps0 * 1e-4 / 1e-5 < 532e-12 := by
  unfold eps0; norm_num

theorem water_245GHz : (9.16 : ℝ) < 73.2 * 0.1273 / (1 + 0.1273 ^ 2) ∧
    (73.2 : ℝ) * 0.1273 / (1 + 0.1273 ^ 2) < 9.18 ∧
    (77.2 : ℝ) < 5.2 + 73.2 / (1 + 0.1273 ^ 2) ∧ (5.2 : ℝ) + 73.2 / (1 + 0.1273 ^ 2) < 77.3 := by
  norm_num

/-- Relative permittivity of argon at 20 °C, 1 atm. -/
axiom epsAr : ℝ
/-- Our bar around the handbook value 1.000517. -/
axiom epsAr_bar : (1.000505 : ℝ) ≤ epsAr ∧ epsAr ≤ 1.000530

/-- `y' = 4πNα'/3` for argon, with N = p/(k_B T). -/
noncomputable def yAr : ℝ := 4 * Real.pi * (101325 / (kB * 293.15)) * 1.6419e-30 / 3

theorem argon_within_error_bar :
    (1.000505 : ℝ) ≤ (1 + 2 * yAr) / (1 - yAr) ∧ (1 + 2 * yAr) / (1 - yAr) ≤ 1.000530 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hy : (1.7215e-4 : ℝ) < yAr ∧ yAr < 1.7220e-4 := by
    unfold yAr kB
    constructor <;> nlinarith
  obtain ⟨y1, y2⟩ := hy
  have hd : 0 < 1 - yAr := by linarith
  constructor
  · rw [le_div_iff₀ hd]; nlinarith
  · rw [div_le_iff₀ hd]; nlinarith

end WikiPhysics.Dielectric
