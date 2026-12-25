import WikiPhysics.Basic

/-!
# Electronic polarizability (קיטוביות אלקטרונית)

**No experimental axiom.** The article's comparisons with refractive indices of gases are
qualitative (static polarizability against optical refractivity, which differ by
dispersion), so no published value with an error bar is matched here. The file checks:
* hydrogen ground state (Dalgarno–Lewis): `α = (2/3)(⟨r²⟩ + ⟨r³⟩/2) = (2/3)(3 + 15/4) = 9/2`
  (atomic units, `a₀³`);
* the Unsöld closure estimate `2⟨z²⟩/ΔE = 2 · 1/(3/8) = 16/3` is an upper bound above `9/2`;
* the uniformly charged sphere (Thomson) model gives `α = R³`, so for `R = a₀` it is
  4.5 times smaller than the exact hydrogen value;
* Lorentz oscillator `α(ω) = α₀ ω₀²/(ω₀² − ω²)`: at `ω = ω₀/2` it is `4α₀/3`;
* Clausius–Mossotti: `(ε − 1)/(ε + 2) = x/3` (with `x = Nα/ε₀`) is equivalent to
  `ε = (1 + 2x/3)/(1 − x/3)`; for small `x`, `ε − 1 ≈ x`.
-/

namespace WikiPhysics.ElectronicPolarizability

theorem hydrogen_dalgarno_lewis : (2 / 3 : ℚ) * (3 + (15 / 2) / 2) = 9 / 2 := by norm_num

theorem unsold_bound : (2 : ℚ) * 1 / (3 / 8) = 16 / 3 ∧ (9 / 2 : ℚ) < 16 / 3 := by
  constructor <;> norm_num

theorem thomson_ratio : (9 / 2 : ℚ) / 1 = 4.5 := by norm_num

theorem lorentz_half (α0 ω0 : ℝ) (hω : ω0 ≠ 0) :
    α0 * ω0 ^ 2 / (ω0 ^ 2 - (ω0 / 2) ^ 2) = 4 / 3 * α0 := by
  have h : ω0 ^ 2 - (ω0 / 2) ^ 2 = 3 / 4 * ω0 ^ 2 := by ring
  rw [h]
  have : ω0 ^ 2 ≠ 0 := pow_ne_zero 2 hω
  field_simp
  ring

theorem clausius_mossotti (ε x : ℝ) (h1 : ε + 2 ≠ 0) (h2 : 1 - x / 3 ≠ 0) :
    (ε - 1) / (ε + 2) = x / 3 ↔ ε = (1 + 2 * x / 3) / (1 - x / 3) := by
  rw [div_eq_iff h1, eq_div_iff h2]
  constructor <;> intro h <;> linarith

end WikiPhysics.ElectronicPolarizability
