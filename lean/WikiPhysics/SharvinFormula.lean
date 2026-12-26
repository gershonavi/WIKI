import WikiPhysics.Basic

/-!
# Sharvin formula (נוסחת שרווין)

**No experimental axiom.** The gold example uses handbook values (mass density 19.30 g/cm³,
molar mass 196.97 g/mol, room-temperature resistivity about 2.2 × 10⁻⁸ Ω m), and the GaAs
example a typical two-dimensional electron density. These are illustrative inputs; no single
measured contact resistance with a published error bar is compared with the theory.
The quantum of resistance `h/(2e²)` uses the exact SI constants.

What is checked (exact algebra):
* `maxwell_two_halves`: two half-spaces in series, `2 · ρ/(4a) = ρ/(2a)`.
* `flux_conductance`: with `g = 3n/(m v²)`, `σ = n e² τ/m`, `l = v τ`, the kinetic result
  `e² g v A/4` equals `3σA/(4l)`.
* `sharvin_landauer`: with `n = k³/(3π²)`, `m v = hb k`, `h = 2πhb`, the classical
  `4 ρl/(3π a²)` with `ρl = hbk/(n e²)` equals `(h/(2e²)) (2/(k a))²`.
* `channels_3d`: `π k²/((2π)²/A) = A k²/(4π)`, and for `A = π a²` this is `(k a/2)²`.
* `flux_2d`: `e² (m/(πhb²)) (hbk/m) W/π = (e²/(πhb)) (kW/π)`, and `e²/(πhb) = 2e²/h`.
* `ratio_sharvin_maxwell`: `R_S/R_M = (8/(3π)) (l/a)`.
* Numbers: `h/(2e²) ∈ (12906.40, 12906.41)` Ω; gold `n ∈ (5.900, 5.901) × 10²⁸` m⁻³ and
  `k_F ∈ (1.204, 1.205) × 10¹⁰` m⁻¹ (cube bounds); `(k_F a/2)²` for a = 10 nm and 1 nm;
  `R_S ∈ (3.55, 3.57)` Ω and `(355, 357)` Ω; Maxwell resistances 1.10 Ω and 0.011 Ω;
  the single-channel radius `2/k_F ∈ (0.1659, 0.1662)` nm; `k_F W/π ∈ (10.9, 11.0)` for GaAs.

Not checked: the disc capacitance `8εa`, Wexler's function Γ(K), the hard-wall mode count
(Bessel zeros) and the value of ρl from the free-electron model for gold (8.4 × 10⁻¹⁶ Ω m²),
which is only used through the identity above.
-/

namespace WikiPhysics.SharvinFormula
open WikiPhysics

noncomputable section

theorem maxwell_two_halves (ρ a : ℝ) (ha : a ≠ 0) : 2 * (ρ / (4 * a)) = ρ / (2 * a) := by
  first | (field_simp; ring) | field_simp

theorem flux_conductance (e n m v τ A : ℝ) (hm : m ≠ 0) (hv : v ≠ 0) (hτ : τ ≠ 0) :
    e ^ 2 * (3 * n / (m * v ^ 2)) * v * A / 4 = 3 * (n * e ^ 2 * τ / m) * A / (4 * (v * τ)) := by
  first | (field_simp; ring) | field_simp

theorem sharvin_landauer (hb e k a : ℝ) (hhb : hb ≠ 0) (he : e ≠ 0) (hk : k ≠ 0) (ha : a ≠ 0) :
    4 * (hb * k / (k ^ 3 / (3 * Real.pi ^ 2) * e ^ 2)) / (3 * Real.pi * a ^ 2)
      = (2 * Real.pi * hb) / (2 * e ^ 2) * (2 / (k * a)) ^ 2 := by
  have hp : Real.pi ≠ 0 := Real.pi_pos.ne'
  first | (field_simp; ring) | field_simp

theorem channels_3d (k A : ℝ) : Real.pi * k ^ 2 / ((2 * Real.pi) ^ 2 / A) = A * k ^ 2 / (4 * Real.pi) := by
  have hp : Real.pi ≠ 0 := Real.pi_pos.ne'
  by_cases hA : A = 0
  · subst hA; simp
  · first | (field_simp; ring) | field_simp

theorem channels_circle (k a : ℝ) : Real.pi * a ^ 2 * k ^ 2 / (4 * Real.pi) = (k * a / 2) ^ 2 := by
  have hp : Real.pi ≠ 0 := Real.pi_pos.ne'
  first | (field_simp; ring) | field_simp

theorem flux_2d (e m hb k W : ℝ) (hm : m ≠ 0) (hhb : hb ≠ 0) :
    e ^ 2 * (m / (Real.pi * hb ^ 2)) * (hb * k / m) * (W / Real.pi)
      = e ^ 2 / (Real.pi * hb) * (k * W / Real.pi) := by
  have hp : Real.pi ≠ 0 := Real.pi_pos.ne'
  first | (field_simp; ring) | field_simp

theorem quantum_2d (e hb : ℝ) (hhb : hb ≠ 0) : e ^ 2 / (Real.pi * hb) = 2 * e ^ 2 / (2 * Real.pi * hb) := by
  have hp : Real.pi ≠ 0 := Real.pi_pos.ne'
  first | (field_simp; ring) | field_simp

theorem ratio_sharvin_maxwell (ρl ρ a : ℝ) (hρ : ρ ≠ 0) (ha : a ≠ 0) :
    (4 * ρl / (3 * Real.pi * a ^ 2)) / (ρ / (2 * a)) = 8 / (3 * Real.pi) * (ρl / ρ / a) := by
  have hp : Real.pi ≠ 0 := Real.pi_pos.ne'
  first | (field_simp; ring) | field_simp

/-! ## Numbers -/

/-- Resistance quantum `h/(2e²)` from the exact SI constants. -/
def R0 : ℝ := h / (2 * e ^ 2)

theorem R0_bounds : (12906.40 : ℝ) < R0 ∧ R0 < 12906.41 := by
  unfold R0 h e; constructor <;> norm_num

theorem gold_density : (5.900e28 : ℝ) < 19300 * 6.02214076e23 / 0.19697 ∧
    (19300 * 6.02214076e23 / 0.19697 : ℝ) < 5.901e28 := by
  constructor <;> norm_num

lemma pi_sq_bounds : (9.869 : ℝ) < Real.pi ^ 2 ∧ Real.pi ^ 2 < 9.8697 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have q1 : (3.1415 : ℝ) ^ 2 < Real.pi ^ 2 := pow_lt_pow_left₀ p1 (by norm_num) (by norm_num)
  have q2 : Real.pi ^ 2 < (3.1416 : ℝ) ^ 2 := pow_lt_pow_left₀ p2 Real.pi_pos.le (by norm_num)
  constructor <;> nlinarith

theorem kF_gold (k : ℝ) (hk : 0 < k) (h3 : k ^ 3 = 3 * Real.pi ^ 2 * 5.9e28) :
    1.204e10 < k ∧ k < 1.205e10 := by
  obtain ⟨q1, q2⟩ := pi_sq_bounds
  constructor
  · by_contra hc; push_neg at hc
    have := pow_le_pow_left₀ hk.le hc 3
    nlinarith
  · by_contra hc; push_neg at hc
    have := pow_le_pow_left₀ (by norm_num) hc 3
    nlinarith

theorem channels_10nm : (3624 : ℝ) < (1.2044e10 * 10e-9 / 2) ^ 2 ∧ (1.2044e10 * 10e-9 / 2 : ℝ) ^ 2 < 3627 := by
  constructor <;> norm_num

theorem channels_1nm : (36.2 : ℝ) < (1.2044e10 * 1e-9 / 2) ^ 2 ∧ (1.2044e10 * 1e-9 / 2 : ℝ) ^ 2 < 36.3 := by
  constructor <;> norm_num

theorem RS_10nm : (3.55 : ℝ) < 12906.4 / 3626.6 ∧ (12906.4 / 3626.6 : ℝ) < 3.57 := by
  constructor <;> norm_num

theorem RS_1nm : (355 : ℝ) < 12906.4 / 36.266 ∧ (12906.4 / 36.266 : ℝ) < 357 := by
  constructor <;> norm_num

theorem RM_values : (2.2e-8 : ℝ) / (2 * 10e-9) = 1.1 ∧ (2.2e-10 : ℝ) / (2 * 10e-9) = 0.011 := by
  constructor <;> norm_num

theorem single_channel_radius : (0.1659e-9 : ℝ) < 2 / 1.2044e10 ∧ (2 / 1.2044e10 : ℝ) < 0.1662e-9 := by
  constructor <;> norm_num

theorem gaas_channels : (10.9 : ℝ) < 1.373e8 * 250e-9 / Real.pi ∧ 1.373e8 * 250e-9 / Real.pi < 11.0 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hp : 0 < Real.pi := Real.pi_pos
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

end

end WikiPhysics.SharvinFormula
