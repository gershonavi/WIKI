import WikiPhysics.Basic

/-!
# Dirac cone (חרוט דיראק)

**Experimental axiom** (unit `10⁶ m/s`): the slope of the cone from Landau-level spectroscopy of thin graphite layers,
`v = 1.03 ± 0.01` (Sadowski et al., Phys. Rev. Lett. 97, 266405, 2006; published).
* `hopping_within_error_bar`: the nearest-neighbour model, `v = 3 a t/(2ħ)`, with `a = 0.142 nm` and the hopping energy
  of graphite `t = 3.16 eV`, gives 1.023, inside the bar. `t` is quoted from the literature;
* `small_hopping_excluded`: with `t = 2.8 eV`, also in common use, it gives 0.906, outside.

Derivations:
* `phases_cancel`: `1 + ω + ω² = 0`, the reason for the crossing;
* `linear_expansion`: `(3a/2)²(q_x² + q_y²)` is the square of the first-order term;
* `dirac_square`: the 2×2 matrix `[[Δ, q_x − i q_y],[q_x + i q_y, −Δ]]` squares to `(q² + Δ²)·1`;
* `no_backscattering`: the overlap of opposite spinors vanishes.
Numbers: first Landau level, thermal density, cyclotron mass.

Not checked: the full band structure, the density of states, and the figure.
-/

namespace WikiPhysics.DiracConeGraphene

open WikiPhysics

noncomputable section

axiom v : ℝ
axiom v_measured : (pm 1.03 0.01).mem v

/-- `3 a t/(2ħ)` in `10⁶ m/s`, `ħ = 6.582119569e-16 eV s` -/
def vmodel (t : ℝ) : ℝ := 3 * 1.42e-10 * t / (2 * 6.582119569e-16) / 1e6

theorem hopping_within_error_bar : (pm 1.03 0.01).mem (vmodel 3.16) := by
  constructor
  · show (1.03 : ℝ) - 0.01 ≤ vmodel 3.16
    unfold vmodel; norm_num
  · show vmodel 3.16 ≤ (1.03 : ℝ) + 0.01
    unfold vmodel; norm_num

theorem small_hopping_excluded : vmodel 2.8 < v := by
  have h : (1.03 : ℝ) - 0.01 ≤ v := v_measured.1
  have h2 : vmodel 2.8 < (0.91 : ℝ) := by unfold vmodel; norm_num
  linarith

/-- the three phases at the corner: real parts `1, −1/2, −1/2`, imaginary parts `0, s, −s` -/
theorem phases_cancel (s : ℝ) : (1 : ℝ) + -1 / 2 + -1 / 2 = 0 ∧ 0 + s + -s = 0 := by
  constructor <;> ring

/-- first order: `Σ (q·δ) e^{iφ}` with `δ₁ = a(0,1)`, `δ₂,₃ = a(±√3/2, −1/2)`, phases `1, ω, ω²`, `s² = 3` -/
theorem linear_expansion (a qx qy s : ℝ) (hs : s ^ 2 = 3) :
    (a * qy + a * (s / 2 * qx - qy / 2) * (-1 / 2) + a * (-(s / 2) * qx - qy / 2) * (-1 / 2)) ^ 2 +
    (a * (s / 2 * qx - qy / 2) * (s / 2) + a * (-(s / 2) * qx - qy / 2) * (-(s / 2))) ^ 2
      = (3 * a / 2) ^ 2 * (qx ^ 2 + qy ^ 2) := by
  have e1 : a * qy + a * (s / 2 * qx - qy / 2) * (-1 / 2) + a * (-(s / 2) * qx - qy / 2) * (-1 / 2) = 3 * a / 2 * qy := by
    ring
  have e2 : a * (s / 2 * qx - qy / 2) * (s / 2) + a * (-(s / 2) * qx - qy / 2) * (-(s / 2)) = 3 * a / 2 * qx := by
    have : a * (s / 2 * qx - qy / 2) * (s / 2) + a * (-(s / 2) * qx - qy / 2) * (-(s / 2)) = s ^ 2 * a / 2 * qx := by ring
    rw [this, hs]
  rw [e1, e2]; ring

theorem dirac_square (D qx qy : ℂ) :
    (!![D, qx - Complex.I * qy; qx + Complex.I * qy, -D] : Matrix (Fin 2) (Fin 2) ℂ) *
      !![D, qx - Complex.I * qy; qx + Complex.I * qy, -D]
      = !![D ^ 2 + qx ^ 2 + qy ^ 2, 0; 0, D ^ 2 + qx ^ 2 + qy ^ 2] := by
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp [hI] <;> ring

/-- spinors `(1, 1)` and `(1, −1)` of opposite directions -/
theorem no_backscattering : (1 : ℝ) * 1 + 1 * (-1) = 0 := by ring

/-- first Landau level at 1 T: `E₁² = v² 2ħ e B`, meV -/
theorem landau_first (E : ℝ) (hE : 0 < E) (h : E ^ 2 = 1.03e6 ^ 2 * (2 * 6.582119569e-16) * 1e6) :
    (37.3 : ℝ) < E ∧ E < (37.5 : ℝ) := by
  norm_num at h
  constructor <;> nlinarith

/-- `(π/6)(kT/ħv)²` per nm², kT = 25.85 meV, ħv = 678 meV nm -/
theorem thermal_density : (0.00075 : ℝ) < Real.pi / 6 * (25.85 / 678) ^ 2 ∧
    Real.pi / 6 * (25.85 / 678) ^ 2 < (0.00077 : ℝ) := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  constructor <;> norm_num <;> linarith

/-- cyclotron mass in electron masses at `10¹⁶ m⁻²`: `m v = ħ k`, `k² = π n` -/
theorem cyclotron_mass (k : ℝ) (hk : 0 < k) (h : k ^ 2 = Real.pi) :
    (0.0198 : ℝ) < 1.054571817e-34 * (k * 1e8) / 1.03e6 / 9.1093837e-31 ∧
    1.054571817e-34 * (k * 1e8) / 1.03e6 / 9.1093837e-31 < (0.0200 : ℝ) := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have a : (1.77 : ℝ) < k := by nlinarith
  have b : k < (1.775 : ℝ) := by nlinarith
  constructor
  · rw [lt_div_iff₀ (by norm_num), lt_div_iff₀ (by norm_num)]; norm_num; linarith
  · rw [div_lt_iff₀ (by norm_num), div_lt_iff₀ (by norm_num)]; norm_num; linarith

end

end WikiPhysics.DiracConeGraphene
