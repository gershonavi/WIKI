import WikiPhysics.Basic

/-!
# Magnetic properties of the electron gas (התכונות המגנטיות של גז האלקטרונים)

No experimental axiom. The sodium electron density 2.65 × 10²⁸ m⁻³ and its free-electron
Fermi energy 3.241 eV are input numbers; `μ_B = 9.2740100657 × 10⁻²⁴ J/T` and `μ₀ = 4π × 10⁻⁷`
are used as input numbers.

Exact checks:
* Pauli: spin-split bands shifted by `∓μ_B B` give `M = μ_B (n↑ − n↓) = μ_B² g(E_F) B`, and with
  `g(E_F) = 3n/(2E_F)` the susceptibility is `χ_P = 3μ₀ n μ_B²/(2E_F)`;
* ratio to the Curie law of free spins `μ₀ n μ_B²/(k_B T)`: `χ_P/χ_C = 3k_BT/(2E_F)`;
* Landau diamagnetism `χ_L = −χ_P/3` for free electrons, so the total is `(2/3) χ_P`;
* sodium: `χ_P` between 8.27 × 10⁻⁶ and 8.28 × 10⁻⁶ (π bounds);
* Onsager for a spherical Fermi surface: `F = ħ A/(2π e)` with `A = π k_F²` equals `ħ k_F²/(2e)`.
-/

namespace WikiPhysics.ElectronGasMagnetism

open WikiPhysics Real

theorem pauli_magnetization (μB g B : ℝ) :
    μB * (g / 2 * (μB * B) - g / 2 * (-(μB * B))) = μB ^ 2 * g * B := by ring

theorem pauli_chi (μ0 n μB EF : ℝ) (hE : EF ≠ 0) :
    μ0 * μB ^ 2 * (3 * n / (2 * EF)) = 3 * μ0 * n * μB ^ 2 / (2 * EF) := by ring

theorem pauli_over_curie (μ0 n μB EF kT : ℝ) (hE : EF ≠ 0) (hk : kT ≠ 0) (h0 : μ0 ≠ 0) (hn : n ≠ 0) (hB : μB ≠ 0) :
    (3 * μ0 * n * μB ^ 2 / (2 * EF)) / (μ0 * n * μB ^ 2 / kT) = 3 * kT / (2 * EF) := by
  field_simp <;> ring

theorem landau_total (χP : ℝ) : χP + (-χP / 3) = 2 / 3 * χP := by ring

noncomputable def chiP_Na : ℝ :=
  3 * (4 * π * 1e-7) * 2.65e28 * (9.2740100657e-24) ^ 2 / (2 * (3.241 * e))

theorem sodium_pauli : 8.27e-6 < chiP_Na ∧ chiP_Na < 8.28e-6 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  unfold chiP_Na e
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith

theorem onsager_sphere (hb k e' : ℝ) (he : e' ≠ 0) :
    hb * (π * k ^ 2) / (2 * π * e') = hb * k ^ 2 / (2 * e') := by
  have hpi : π ≠ 0 := Real.pi_pos.ne'
  field_simp <;> ring

end WikiPhysics.ElectronGasMagnetism
