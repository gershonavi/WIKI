import WikiPhysics.Basic

/-!
# Landau diamagnetism (דיאמגנטיות לנדאו)

Experimental axiom: the conduction-electron **spin** susceptibility of sodium
from conduction-electron spin resonance (Schumacher & Slichter 1956),
`χ_s = (0.95 ± 0.10)·10⁻⁶` (cgs volume units).

Honest outcome: the free-electron Pauli value `μ_B² g(E_F) = 0.659·10⁻⁶`
(`pauli_bounds`) is **excluded** (`pauli_excluded`): exchange enhances it by
~44%. The Landau orbital term is not separately measured here.

Theory checks:
* `midpoint_sum`: `∑_{n<N} (n + 1/2)² = N³/3 − N/12` — the midpoint
  Euler–Maclaurin correction `−(1/24)[f′]₀ᴺ` behind the `1/24` in `ΔΩ`;
* `landau_ratio`: `ΔΩ = g(ħω_c)²/24` with `ħω_c = 2μ_B B` gives
  `−∂²ΔΩ/∂B² = −(1/3) μ_B² g`, i.e. `χ_L = −χ_P/3` (as an algebraic identity of
  the second-derivative coefficient);
* `cyclotron_1T`: `ħ e·1/m_e` in eV lies in `(1.157e-4, 1.158e-4)`.
-/

namespace WikiPhysics.LandauDiamagnetism

axiom chiSpin : ℝ
axiom chiSpin_bounds : 0.85e-6 ≤ chiSpin ∧ chiSpin ≤ 1.05e-6

noncomputable def chiPauli : ℝ :=
  (9.2740100783e-21) ^ 2 * (1.5 * 2.65e22 / (3.24 * 1.602176634e-12))

theorem pauli_bounds : 0.658e-6 < chiPauli ∧ chiPauli < 0.660e-6 := by
  unfold chiPauli; constructor <;> norm_num

theorem pauli_excluded : chiPauli < chiSpin := by
  have := pauli_bounds; have := chiSpin_bounds; linarith

theorem midpoint_sum (N : ℕ) :
    ∑ n ∈ Finset.range N, ((n : ℝ) + 1 / 2) ^ 2 = (N : ℝ) ^ 3 / 3 - N / 12 := by
  induction N with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem landau_ratio (g μB : ℝ) :
    -(2 * (g / 24 * (2 * μB) ^ 2)) = -(1 / 3) * (μB ^ 2 * g) := by ring

theorem cyclotron_1T :
    (1.157e-4 : ℝ) < 1.054571817e-34 * 1 / 9.1093837e-31 ∧
    (1.054571817e-34 * 1 / 9.1093837e-31 : ℝ) < 1.158e-4 := by
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

end WikiPhysics.LandauDiamagnetism
