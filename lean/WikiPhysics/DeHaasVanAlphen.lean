import WikiPhysics.Basic

/-!
# De Haas–van Alphen effect — אפקט דה האס–ואן אלפן

* **Onsager relation (exact algebra).** `onsager_period`: if the Fermi-surface extremal area `S`
  equals the quantised orbit area `2π e B (n+γ)/ħ` at field `B₁` for level `n` and at `B₂` for
  level `n+1`, then `1/B₂ − 1/B₁ = 2π e/(ħ S)`: the oscillation is periodic in `1/B` with
  frequency `F = ħS/(2πe)`. `sphere_frequency`: for a circle `S = π k_F²`, `F = ħ k_F²/(2e)`.
* **Free-electron copper:** `cu_kF`: with `n = 8.47 × 10²⁸ m⁻³`, `3π² n ∈ (2.50, 2.51) × 10³⁰`
  while `(1.36 × 10¹⁰)³ = 2.515456 × 10³⁰`, so `k_F ≈ 1.36 × 10¹⁰ m⁻¹`; `cu_F`:
  `ħ k_F²/(2e) ∈ (6.08, 6.10) × 10⁴ T`.
* **Two-dimensional electron gas:** `landau_degeneracy`: `e/h ∈ (2.417, 2.419) × 10¹⁴ m⁻² T⁻¹`
  states per level per spin; for `n = 3 × 10¹⁵ m⁻²`, `F = h n/(2e) ∈ (6.20, 6.21) T`
  (`twodeg_frequency`) and the filling factor at 1 T is in `(12.40, 12.41)`.
* **Scales:** `cyclotron_energy`: `ħ e B/m_e` at 10 T is in `(1.157, 1.159) meV`;
  `lk_argument`: `X = 2π² k_B T m_e/(ħ e B)` at 1 K, 10 T is in `(1.46, 1.48)`
  (CODATA bar on `m_e`).
* **Measured value (axiom; the bar is ours and wide).** The belly frequency of copper,
  approximately `5.8 × 10⁴ T` (value from memory), as the axiom `F ∈ [5.5, 6.2] × 10⁴ T`.
  `cu_free_electron_within_error_bar`: the free-electron estimate lies inside. Because the bar
  is wide, this only shows that a nearly spherical Fermi surface is consistent with the data,
  not that the free-electron model is accurate (the neck orbits show it is not).
* **Not checked:** the Lifshitz–Kosevich formula itself, the value `X/sinh X ≈ 0.714`, the
  Dingle factor, and the magnetization curve of the figure (computed numerically).
-/

namespace WikiPhysics.DeHaasVanAlphen
open WikiPhysics Real

noncomputable section

theorem onsager_period (S B₁ B₂ n γ ħ' e' : ℝ) (hS : S ≠ 0) (h1 : B₁ ≠ 0) (h2 : B₂ ≠ 0)
    (hħ : ħ' ≠ 0) (he : e' ≠ 0) (hπ : π ≠ 0) (hn : 0 < n + γ)
    (q1 : S = 2 * π * e' * B₁ * (n + γ) / ħ') (q2 : S = 2 * π * e' * B₂ * (n + 1 + γ) / ħ') :
    1 / B₂ - 1 / B₁ = 2 * π * e' / (ħ' * S) := by
  have n1 : n + γ ≠ 0 := hn.ne'
  have n2 : n + 1 + γ ≠ 0 := by linarith
  have a1 : 1 / B₁ = 2 * π * e' * (n + γ) / (ħ' * S) := by
    rw [q1]; field_simp
  have a2 : 1 / B₂ = 2 * π * e' * (n + 1 + γ) / (ħ' * S) := by
    rw [q2]; field_simp
  rw [a1, a2]
  first | (field_simp; ring) | field_simp | ring

theorem sphere_frequency (ħ' e' k : ℝ) (he : e' ≠ 0) :
    ħ' * (π * k ^ 2) / (2 * π * e') = ħ' * k ^ 2 / (2 * e') := by
  have hp : π ≠ 0 := Real.pi_pos.ne'
  first | (field_simp; ring) | field_simp

def hbar : ℝ := h / (2 * π)

lemma hbar_bounds : (1.0545e-34 : ℝ) < hbar ∧ hbar < 1.0547e-34 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  unfold hbar h
  constructor
  · rw [lt_div_iff₀ (by positivity)]; linarith
  · rw [div_lt_iff₀ (by positivity)]; linarith

lemma pi_sq_bounds : (9.8690 : ℝ) < π ^ 2 ∧ π ^ 2 < 9.8697 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hp := Real.pi_pos
  constructor <;> nlinarith

theorem cu_kF : (2.50e30 : ℝ) < 3 * π ^ 2 * 8.47e28 ∧ 3 * π ^ 2 * 8.47e28 < 2.51e30 ∧
    (1.36e10 : ℝ) ^ 3 = 2.515456e30 := by
  obtain ⟨a, b⟩ := pi_sq_bounds
  refine ⟨by nlinarith, by nlinarith, by norm_num⟩

def F_cu : ℝ := hbar * (1.36e10) ^ 2 / (2 * e)

theorem cu_F : (6.08e4 : ℝ) < F_cu ∧ F_cu < 6.10e4 := by
  obtain ⟨a, b⟩ := hbar_bounds
  unfold F_cu e
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith

theorem landau_degeneracy : (2.417e14 : ℝ) < e / h ∧ e / h < 2.419e14 := by
  unfold e h; constructor <;> norm_num

theorem twodeg_frequency : (6.20 : ℝ) < h * 3e15 / (2 * e) ∧ h * 3e15 / (2 * e) < 6.21 := by
  unfold e h; constructor <;> norm_num

theorem filling_factor : (12.40 : ℝ) < 3e15 * h / (e * 1) ∧ 3e15 * h / (e * 1) < 12.41 := by
  unfold e h; constructor <;> norm_num

/-- `ħ e B / m_e` in eV at `B = 10 T` is `ħ · 10/m_e`. -/
theorem cyclotron_energy : (1.157e-3 : ℝ) < hbar * 10 / m_e ∧ hbar * 10 / m_e < 1.159e-3 := by
  obtain ⟨a, b⟩ := hbar_bounds
  obtain ⟨m1, m2⟩ := m_e_bar
  have hm := m_e_pos
  constructor
  · rw [lt_div_iff₀ hm]; nlinarith
  · rw [div_lt_iff₀ hm]; nlinarith

theorem lk_argument :
    (1.46 : ℝ) < 2 * π ^ 2 * kB * 1 * m_e / (hbar * e * 10) ∧
    2 * π ^ 2 * kB * 1 * m_e / (hbar * e * 10) < 1.48 := by
  obtain ⟨a, b⟩ := hbar_bounds
  obtain ⟨m1, m2⟩ := m_e_bar
  obtain ⟨p1, p2⟩ := pi_sq_bounds
  have hm := m_e_pos
  have hh : 0 < hbar := by linarith
  have hd : 0 < hbar * e * 10 := by unfold e; positivity
  have lo : (9.8690 : ℝ) * 9.1093837111e-31 ≤ π ^ 2 * m_e :=
    mul_le_mul p1.le m1 (by norm_num) (by positivity)
  have hi : π ^ 2 * m_e ≤ (9.8697 : ℝ) * 9.1093837167e-31 :=
    mul_le_mul p2.le m2 hm.le (by norm_num)
  have r : 2 * π ^ 2 * kB * 1 * m_e = 2 * kB * (π ^ 2 * m_e) := by ring
  rw [r]
  constructor
  · rw [lt_div_iff₀ hd]; unfold kB e at *; nlinarith
  · rw [div_lt_iff₀ hd]; unfold kB e at *; nlinarith

/-- Belly dHvA frequency of copper, T (measured). -/
axiom F_cu_belly : ℝ
/-- Approximately 5.8 × 10⁴ T; the wide bar [5.5, 6.2] × 10⁴ T is ours. -/
axiom F_cu_belly_bar : 5.5e4 ≤ F_cu_belly ∧ F_cu_belly ≤ 6.2e4

theorem cu_free_electron_within_error_bar : 5.5e4 ≤ F_cu ∧ F_cu ≤ 6.2e4 := by
  obtain ⟨a, b⟩ := cu_F
  constructor <;> linarith

end

end WikiPhysics.DeHaasVanAlphen
