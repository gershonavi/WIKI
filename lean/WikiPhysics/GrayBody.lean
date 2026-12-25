import WikiPhysics.Basic

/-!
# Gray body (גוף אפור)

Experimental axiom: Earth's global-mean outgoing long-wave radiation measured
from satellites (CERES), `OLR = 240 W/m²`, with **our** bar `± 2 W/m²`.

Theory: gray-body energy balance `OLR = S(1 − A)/4` with `S = 1361 W/m²` and the
Bond albedo `A = 0.29` taken as an **input** (it is itself measured), so this is
a consistency check: `energy_balance_within_error_bar`.

Further checks:
* `two_plates`: from `J₁ = σT₁⁴ − q(1−ε₁)/ε₁`, `J₂ = σT₂⁴ + q(1−ε₂)/ε₂` and
  `q = J₁ − J₂`, it follows `q (1/ε₁ + 1/ε₂ − 1) = σ(T₁⁴ − T₂⁴)`;
* `dewar_factor`: `1/0.02 + 1/0.02 − 1 = 99`;
* `dewar_flux`: `σ(300⁴ − 77⁴)/99 ∈ (4.61, 4.63)` W/m² (σ exact from SI);
* `shields`: `(N+1)` equal resistances divide the flux by `N+1`.
-/

namespace WikiPhysics.GrayBody

axiom OLR : ℝ
axiom OLR_bounds : 238 ≤ OLR ∧ OLR ≤ 242

theorem energy_balance_within_error_bar : |1361 * (1 - 0.29) / 4 - OLR| ≤ 4 := by
  have := OLR_bounds; rw [abs_le]; constructor <;> norm_num <;> linarith

theorem two_plates (σ T1 T2 e1 e2 q J1 J2 : ℝ) (h1 : e1 ≠ 0) (h2 : e2 ≠ 0)
    (hJ1 : J1 = σ * T1 ^ 4 - q * (1 - e1) / e1) (hJ2 : J2 = σ * T2 ^ 4 + q * (1 - e2) / e2)
    (hq : q = J1 - J2) : q * (1 / e1 + 1 / e2 - 1) = σ * (T1 ^ 4 - T2 ^ 4) := by
  rw [hJ1, hJ2] at hq
  field_simp at hq
  have key : q * (e1 + e2 - e1 * e2) = σ * (T1 ^ 4 - T2 ^ 4) * (e1 * e2) := by
    linear_combination hq
  have hs : 1 / e1 + 1 / e2 - 1 = (e1 + e2 - e1 * e2) / (e1 * e2) := by
    first | (field_simp; ring) | field_simp
  rw [hs, mul_div_assoc', div_eq_iff (mul_ne_zero h1 h2)]
  linarith [key]

theorem dewar_factor : (1 / 0.02 + 1 / 0.02 - 1 : ℝ) = 99 := by norm_num

def σ : ℝ := 5.670374419e-8

theorem dewar_flux : 4.61 < σ * (300 ^ 4 - 77 ^ 4) / 99 ∧ σ * (300 ^ 4 - 77 ^ 4) / 99 < 4.63 := by
  unfold σ; constructor <;> norm_num

theorem shields (q0 R : ℝ) (N : ℕ) (hR : R ≠ 0) :
    q0 * R / ((N + 1) * R) = q0 / (N + 1) := by
  have : (N : ℝ) + 1 ≠ 0 := by positivity
  field_simp

end WikiPhysics.GrayBody
