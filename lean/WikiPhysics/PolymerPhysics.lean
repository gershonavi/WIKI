import WikiPhysics.Basic

/-!
# Polymer physics (פיזיקה של פולימרים)

* **Freely jointed chain.** With ⟨rᵢ·rⱼ⟩ = b² δᵢⱼ, ⟨R²⟩ = Σᵢⱼ ⟨rᵢ·rⱼ⟩ = N b² (proved as a finite double sum).
* **Freely rotating chain.** ⟨rᵢ·rⱼ⟩ = b² c^{|i−j|} with c = cos(180° − bond angle); for long chains
  ⟨R²⟩/(Nb²) → 1 + 2c/(1 − c) = (1 + c)/(1 − c). For the tetrahedral-ish C–C–C angle 112°, c = 0.3746:
  between 2.19 and 2.20.
* **Independent hindered rotation** with trans/gauche energy 2.1 kJ/mol at 413 K, ⟨cos φ⟩ = 0.2194:
  C∞ between 3.43 and 3.44.
* **Measured** characteristic ratio of polyethylene: C∞ = 7.0 ± 0.5 (spread of θ-solution and melt values,
  our error bar). The freely jointed (1), freely rotating (2.2) and independent-rotation (3.4) models are
  excluded — the pentane effect (correlated neighbouring torsions) is needed.
* **Flory's argument.** F/kT = R²/(Nb²) + vN²/R³ is stationary iff R⁵ = (3/2)vN³b², hence R ∝ N^{3/5}.
  The swelling factor N^{0.1} at N = 10⁴ lies between 2.51 and 2.52.
* **Numbers.** Polyethylene with N = 10⁴ bonds: √(7·10⁴)·0.154 nm between 40.7 and 40.8 nm.
  λ-DNA (165 Kuhn segments of 100 nm): entropic spring constant 3kT/(Nb²) between 7.4 and 7.5 ·10⁻⁹ N/m.
  Rubber stretched to λ = 2 (G = 1 MPa, ρc = 1100·1900 J m⁻³ K⁻¹): adiabatic heating between 0.47 and 0.48 K.
-/

namespace WikiPhysics.PolymerPhysics

open Finset in
theorem freely_jointed (N : ℕ) (b : ℝ) :
    ∑ i ∈ range N, ∑ j ∈ range N, (if i = j then b ^ 2 else 0) = N * b ^ 2 := by
  have h : ∀ i ∈ range N, ∑ j ∈ range N, (if i = j then b ^ 2 else 0) = b ^ 2 := by
    intro i hi
    rw [Finset.sum_ite_eq]
    simp [hi]
  rw [Finset.sum_congr rfl h]
  simp

theorem freely_rotating_limit (c : ℝ) (hc : c ≠ 1) : 1 + 2 * c / (1 - c) = (1 + c) / (1 - c) := by
  have h : (1 - c) ≠ 0 := sub_ne_zero.mpr (Ne.symm hc)
  first | (field_simp; ring) | field_simp

theorem freely_rotating_pe : (2.19 : ℝ) < (1 + 0.3746) / (1 - 0.3746) ∧ (1 + 0.3746 : ℝ) / (1 - 0.3746) < 2.20 := by
  norm_num

theorem independent_rotation_pe :
    (3.43 : ℝ) < (1 + 0.3746) / (1 - 0.3746) * ((1 + 0.2194) / (1 - 0.2194)) ∧
    (1 + 0.3746 : ℝ) / (1 - 0.3746) * ((1 + 0.2194) / (1 - 0.2194)) < 3.44 := by norm_num

axiom cInfPE : ℝ
axiom cInfPE_bar : (pm 7.0 0.5).mem cInfPE

theorem freely_jointed_excluded : ¬ (pm 7.0 0.5).mem 1 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem freely_rotating_excluded : ¬ (pm 7.0 0.5).mem ((1 + 0.3746) / (1 - 0.3746)) := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem independent_rotation_excluded :
    ¬ (pm 7.0 0.5).mem ((1 + 0.3746) / (1 - 0.3746) * ((1 + 0.2194) / (1 - 0.2194))) := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

theorem flory_stationary (N b v R : ℝ) (hN : 0 < N) (hb : 0 < b) (hR : 0 < R) :
    2 * R / (N * b ^ 2) = 3 * v * N ^ 2 / R ^ 4 ↔ R ^ 5 = 3 / 2 * v * N ^ 3 * b ^ 2 := by
  have h1 : N * b ^ 2 ≠ 0 := by positivity
  have h2 : R ^ 4 ≠ 0 := by positivity
  rw [div_eq_div_iff h1 h2]
  constructor
  · intro h
    linear_combination h / 2
  · intro h
    linear_combination 2 * h

theorem swelling_1e4 : (2.51 : ℝ) ^ 10 < 1e4 ∧ (1e4 : ℝ) < 2.52 ^ 10 := by norm_num

theorem pe_size : (40.7 : ℝ) < Real.sqrt 7e4 * 0.154 ∧ Real.sqrt 7e4 * 0.154 < 40.8 := by
  have l : (264.5 : ℝ) < Real.sqrt 7e4 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have u : Real.sqrt 7e4 < 264.6 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> nlinarith

theorem dna_spring : (7.4e-9 : ℝ) < 3 * 4.114e-21 / (165 * (1e-7) ^ 2) ∧ 3 * 4.114e-21 / (165 * (1e-7 : ℝ) ^ 2) < 7.5e-9 := by
  norm_num

theorem rubber_heating : (0.47 : ℝ) < 1e6 / (1100 * 1900) ∧ (1e6 : ℝ) / (1100 * 1900) < 0.48 := by norm_num

/-- Rubber at stretch λ = 2: (λ² + 2/λ − 3)/2 = 1, so the stored work per volume is G. -/
theorem rubber_work : ((2 : ℝ) ^ 2 + 2 / 2 - 3) / 2 = 1 := by norm_num

end WikiPhysics.PolymerPhysics
