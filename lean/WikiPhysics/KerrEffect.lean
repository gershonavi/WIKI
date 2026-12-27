import Mathlib

/-!
# Kerr effect (אפקט קר)

What is checked:
* `birefringence`: with the electronic (Kleinman) ratio 3 : 1, the parallel and perpendicular
  index shifts `3χE²/(2n)` and `χE²/(2n)` differ by `χE²/n`.
* `n2_from_chi3`: `Δn = (3χ/(8n))·|E|²` with `|E|² = 2I/(n ε₀ c)` is `3χ I/(4 n² ε₀ c)`.
* `orient_identity`: the small-field Boltzmann average
  `(1/3 + x²/10)/(1 + x²/6) − 1/3 = (2x²/45)/(1 + x²/6)`, so `⟨cos²θ⟩ − 1/3 ≈ 2x²/45`;
  `orient_number`: `x = μE/(kT)` for nitrobenzene in a Kerr cell lies in (0.0049, 0.0050).
* `halfwave_field`, `water_halfwave`: `E² = 1/(2KL)` for the article's cells.
* `nitro_halfwave_within_bar`: from the Kerr constant of nitrobenzene, the half-wave voltage of a
  5 cm cell with a 1 cm gap lies between 14.9 kV and 20.5 kV.
* `fibre_gamma`, `spm_phase`: `γ = 2π n₂/(λ A)` ≈ 1.37 /(W km) and `γPL` ≈ 13.7 rad.
* `self_focus_estimate`, `marburger`: the two critical-power numbers of the article.
* `moke_linear`: the algebra of the small-signal polar Kerr angle,
  `(2/(n+1)²)(1/n) / ((n−1)/(n+1)) = 2/(n(n²−1))`.

**Experimental axiom (our bar).** `nitrobenzene_K`: `2.4e-12 < K < 4.5e-12 m/V²`. This is our
bar: it spans the spread between sources (about 2.4e-12 in optics textbooks, 4.4e-12 on the
English Wikipedia page), not a published uncertainty. The other material constants
(K of water 9.4e-14 m/V², n₂ = 2.7e-20 m²/W, μ = 4.0 D) are used as inputs only.

Not checked: the tensor symmetry argument, the Langevin integral itself, the MOKE complex
reflection coefficients and the figure.
-/

namespace WikiPhysics.KerrEffect

noncomputable section

theorem birefringence (χ E n : ℝ) (hn : n ≠ 0) :
    3 * χ * E ^ 2 / (2 * n) - χ * E ^ 2 / (2 * n) = χ * E ^ 2 / n := by
  first | (field_simp; ring) | field_simp

theorem n2_from_chi3 (χ n I ε c : ℝ) (hn : n ≠ 0) (hε : ε ≠ 0) (hc : c ≠ 0) :
    3 * χ / (8 * n) * (2 * I / (n * ε * c)) = 3 * χ * I / (4 * n ^ 2 * ε * c) := by
  first | (field_simp; ring) | field_simp

theorem orient_identity (x : ℝ) :
    (1 / 3 + x ^ 2 / 10) / (1 + x ^ 2 / 6) - 1 / 3 = (2 * x ^ 2 / 45) / (1 + x ^ 2 / 6) := by
  have h : (1 + x ^ 2 / 6) ≠ 0 := by positivity
  first | (field_simp; ring) | field_simp

theorem orient_number :
    (0.0049 : ℝ) < 4.0 * 3.336e-30 * 1.5e6 / (1.380649e-23 * 293) ∧
      4.0 * 3.336e-30 * 1.5e6 / (1.380649e-23 * 293) < (0.0050 : ℝ) := by
  constructor <;> norm_num

/-- Nitrobenzene, `K = 4.4e-12`, `L = 5 cm`: `E_half² = 1/(2KL)` lies between `(1.50e6)²` and
`(1.51e6)²` V²/m². -/
theorem halfwave_field :
    (1.50e6 : ℝ) ^ 2 < 1 / (2 * 4.4e-12 * 0.05) ∧ 1 / (2 * 4.4e-12 * 0.05) < (1.51e6 : ℝ) ^ 2 := by
  constructor <;> norm_num

/-- Water, `K = 9.4e-14`, gap 1 cm: `V_half² = d²/(2KL)` lies between `(103 kV)²` and `(104 kV)²`. -/
theorem water_halfwave :
    (1.03e5 : ℝ) ^ 2 < 0.01 ^ 2 / (2 * 9.4e-14 * 0.05) ∧
      0.01 ^ 2 / (2 * 9.4e-14 * 0.05) < (1.04e5 : ℝ) ^ 2 := by
  constructor <;> norm_num

/-- Kerr constant of nitrobenzene (m/V²), our bar spanning the literature spread. -/
axiom K_nitro : ℝ
axiom nitrobenzene_K : (2.4e-12 : ℝ) < K_nitro ∧ K_nitro < (4.5e-12 : ℝ)

/-- `V_half² = d²/(2 K L) = 1e-3 / K` for `d = 1 cm`, `L = 5 cm`; it lies between `(14.9 kV)²`
and `(20.5 kV)²` for every `K` in the bar. -/
theorem nitro_halfwave_within_bar :
    (14900 : ℝ) ^ 2 < 0.01 ^ 2 / (2 * K_nitro * 0.05) ∧
      0.01 ^ 2 / (2 * K_nitro * 0.05) < (20500 : ℝ) ^ 2 := by
  obtain ⟨hl, hu⟩ := nitrobenzene_K
  have hK : 0 < K_nitro := by linarith
  have hy : 0.01 ^ 2 / (2 * K_nitro * 0.05) * K_nitro = (1e-3 : ℝ) := by
    first | (field_simp; norm_num) | field_simp | (field_simp; ring)
  generalize 0.01 ^ 2 / (2 * K_nitro * 0.05) = y at hy ⊢
  constructor <;> nlinarith

/-- Fibre nonlinearity, `n₂ = 2.7e-20 m²/W`, `λ = 1.55 μm`, `A = 80 μm²`:
`1.36e-3 < γ < 1.38e-3` 1/(W m). -/
theorem fibre_gamma :
    (1.36e-3 : ℝ) < 2 * Real.pi * 2.7e-20 / (1.55e-6 * 80e-12) ∧
      2 * Real.pi * 2.7e-20 / (1.55e-6 * 80e-12) < (1.38e-3 : ℝ) := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have e : 2 * Real.pi * 2.7e-20 / (1.55e-6 * 80e-12)
      = Real.pi * (2 * 2.7e-20 / (1.55e-6 * 80e-12)) := by ring
  rw [e]
  constructor <;> nlinarith

/-- `φ = γ P L` with `P = 1 W`, `L = 10 km`. -/
theorem spm_phase (γ : ℝ) (h1 : (1.36e-3 : ℝ) < γ) (h2 : γ < 1.38e-3) :
    (13.6 : ℝ) < γ * 1 * 1e4 ∧ γ * 1 * 1e4 < (13.8 : ℝ) := by
  constructor <;> nlinarith

/-- Chiao–Garmire–Townes estimate `π(1.22 λ)²/(8 n₀ n₂)` for fused silica at 800 nm:
between 9.5 MW and 9.6 MW. -/
theorem self_focus_estimate :
    (9.5e6 : ℝ) < Real.pi * (1.22 * 8e-7) ^ 2 / (8 * 1.45 * 2.7e-20) ∧
      Real.pi * (1.22 * 8e-7) ^ 2 / (8 * 1.45 * 2.7e-20) < (9.6e6 : ℝ) := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have e : Real.pi * (1.22 * 8e-7) ^ 2 / (8 * 1.45 * 2.7e-20)
      = Real.pi * ((1.22 * 8e-7) ^ 2 / (8 * 1.45 * 2.7e-20)) := by ring
  rw [e]
  constructor <;> nlinarith

/-- Marburger's `3.77 λ²/(8π n₀ n₂)`: between 2.4 MW and 2.5 MW. -/
theorem marburger :
    (2.4e6 : ℝ) < 3.77 * (8e-7) ^ 2 / (8 * Real.pi * 1.45 * 2.7e-20) ∧
      3.77 * (8e-7) ^ 2 / (8 * Real.pi * 1.45 * 2.7e-20) < (2.5e6 : ℝ) := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have hp : 0 < Real.pi := Real.pi_pos
  have hy : 3.77 * (8e-7) ^ 2 / (8 * Real.pi * 1.45 * 2.7e-20) * Real.pi
      = 3.77 * (8e-7) ^ 2 / (8 * 1.45 * 2.7e-20) := by
    have hp' : Real.pi ≠ 0 := ne_of_gt hp
    first | (field_simp; ring) | field_simp
  generalize 3.77 * (8e-7) ^ 2 / (8 * Real.pi * 1.45 * 2.7e-20) = y at hy ⊢
  norm_num at hy
  constructor <;> nlinarith

/-- Small-signal polar Kerr angle: `Φ = −ε_xy/(n(n²−1))`; the algebraic step. -/
theorem moke_linear (n : ℝ) (h : 1 < n) :
    (2 / (n + 1) ^ 2 * (1 / n)) / ((n - 1) / (n + 1)) = 2 / (n * (n ^ 2 - 1)) := by
  have h1 : n - 1 ≠ 0 := by linarith
  have h2 : n + 1 ≠ 0 := by linarith
  have h3 : n ≠ 0 := by linarith
  have h4 : n ^ 2 - 1 ≠ 0 := by
    have : 0 < n ^ 2 - 1 := by nlinarith
    exact ne_of_gt this
  first | (field_simp; ring) | field_simp

/-- Optical Kerr index change in glass at 1 GW/cm² = 1e13 W/m²: `Δn = n₂ I = 2.7e-7`. -/
theorem glass_dn : (2.7e-20 : ℝ) * 1e13 = 2.7e-7 := by norm_num

end

end WikiPhysics.KerrEffect
