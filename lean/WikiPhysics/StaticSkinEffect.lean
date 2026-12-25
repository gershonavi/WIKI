import WikiPhysics.Basic

/-!
# Static skin effect (אפקט סקין סטטי)

No experimental axiom. The order-of-magnitude estimate in the article is checked as algebra;
the Fermi wave number 10¹⁰ m⁻¹, the field 5 T and the mean free path 1 mm are input numbers.

Exact checks (with `γ = 1/(ω_c τ)`, `R_c = γ l`):
* compensated metal: bulk conductivity `σ_b = σ₀ γ²`, surface layer `σ_s = σ₀ γ` of width
  `R_c = γ l`; the ratio of the currents `σ_s R_c/(σ_b d) = l/d` does not depend on the field;
* total conductance per unit width `σ_b d + σ_s R_c = σ₀ γ² (d + l)`;
* cyclotron radius `ħk_F/(eB)` for `k_F = 10¹⁰ m⁻¹` and `B = 5 T` is between 1.316 and 1.317 µm,
  so with `l = 1 mm` one has `ω_c τ = l/R_c` between 759 and 760.
-/

namespace WikiPhysics.StaticSkinEffect

open WikiPhysics Real

def hbar : ℝ := 1.054571817e-34

theorem current_ratio (σ0 γ l d : ℝ) (hσ : σ0 ≠ 0) (hγ : γ ≠ 0) (hd : d ≠ 0) :
    (σ0 * γ) * (γ * l) / ((σ0 * γ ^ 2) * d) = l / d := by
  rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero hσ (pow_ne_zero 2 hγ)) hd) hd]
  ring

theorem total_conductance (σ0 γ l d : ℝ) :
    (σ0 * γ ^ 2) * d + (σ0 * γ) * (γ * l) = σ0 * γ ^ 2 * (d + l) := by ring

theorem cyclotron_radius :
    1.316e-6 < hbar * 1e10 / (e * 5) ∧ hbar * 1e10 / (e * 5) < 1.317e-6 := by
  unfold hbar e
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

theorem omega_c_tau : 759 < (1e-3 : ℝ) / 1.317e-6 ∧ (1e-3 : ℝ) / 1.316e-6 < 760 := by
  constructor <;> norm_num

end WikiPhysics.StaticSkinEffect
