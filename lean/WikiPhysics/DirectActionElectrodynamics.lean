import WikiPhysics.Basic

/-!
# Direct-action electrodynamics (תורת הפעולה הישירה באלקטרודינמיקה)

* **Measured inputs (published CODATA 2022 bars).** The classical electron radius
  `r_e = 2.8179403205(13) × 10⁻¹⁵ m` and the vacuum permittivity
  `ε0 = 8.8541878188(14) × 10⁻¹² F/m` are axioms with their published one-sigma bars.
* **No direct experimental test.** The radiation-reaction time `τ = 2r_e/(3c)` is not measured
  directly; `tau_within_error_bar` only propagates the CODATA bar of `r_e` into
  `τ ∈ [6.266424, 6.266426] × 10⁻²⁴ s`, and `missing_two_thirds_excluded` shows that dropping
  the factor 2/3 (τ = r_e/c) falls outside that interval.
* **Exact algebra of the theory.**
  - the two roots of `δ(c²(t₁ − t₂)² − r²)` each contribute `1/(2cr)` (half retarded, half
    advanced), and the static Fokker action reduces to `−∫ e₁e₂/r dt` (`static_fokker`);
  - the absorber condition `ΣR − ΣA = 0` turns the time-symmetric field of the other charges
    into `ΣR_others + (R_self − A_self)/2` (`absorber_identity`);
  - the odd terms of the retarded-minus-advanced expansion give `−1/3 + 1 = 2/3`, the coefficient
    of the Abraham–Lorentz force (`reaction_coefficient`);
  - the runaway solution `a(t) = a₀ e^{t/τ}` of `τ ȧ = a` (`runaway`).
* **Arithmetic.** The Coulomb energy of two electrons 1 nm apart (≈ 1.440 eV), the radius at
  which the electrostatic self-energy of a shell equals `mc²` (`r_e/2`), and `ħ/τ ≈ 105 MeV`.
  π is bounded with Mathlib's `Real.pi_gt_d6` and `Real.pi_lt_d6`.
* **Not checked.** The variation of the Fokker action, the Liénard–Wiechert fields, the
  Darwin Lagrangian and the completeness of the absorber are not formalised.
-/

namespace WikiPhysics.DirectActionElectrodynamics
open WikiPhysics

noncomputable section

/-! ## Measured inputs -/

/-- Classical electron radius, m. -/
axiom rE : ℝ
/-- CODATA 2022: r_e = 2.8179403205(13) × 10⁻¹⁵ m. -/
axiom rE_bar : (pm 2.8179403205e-15 1.3e-24).mem rE

/-- Vacuum permittivity, F/m. -/
axiom eps0 : ℝ
/-- CODATA 2022: ε0 = 8.8541878188(14) × 10⁻¹² F/m. -/
axiom eps0_bar : (pm 8.8541878188e-12 1.4e-21).mem eps0

/-! ## Radiation-reaction time -/

/-- τ = 2 r_e / (3c). -/
def tau : ℝ := 2 * rE / (3 * c)

theorem tau_within_error_bar : 6.266424e-24 ≤ tau ∧ tau ≤ 6.266426e-24 := by
  have h1 : 2.8179403205e-15 - 1.3e-24 ≤ rE := rE_bar.1
  have h2 : rE ≤ 2.8179403205e-15 + 1.3e-24 := rE_bar.2
  unfold tau c
  constructor
  · rw [le_div_iff₀ (by norm_num)]; linarith
  · rw [div_le_iff₀ (by norm_num)]; linarith

theorem missing_two_thirds_excluded : 6.266426e-24 < rE / c := by
  have h1 : 2.8179403205e-15 - 1.3e-24 ≤ rE := rE_bar.1
  unfold c
  rw [lt_div_iff₀ (by norm_num)]; linarith

/-- ħ/τ expressed in electron-volts, h/(2π τ e), is about 105 MeV. -/
theorem hbar_over_tau_eV :
    1.0503e8 < h / (2 * Real.pi * tau * e) ∧ h / (2 * Real.pi * tau * e) < 1.0505e8 := by
  obtain ⟨t1, t2⟩ := tau_within_error_bar
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  have ht : 0 < tau := by linarith
  have hx1 : 3.141592 * 6.266424e-24 ≤ Real.pi * tau := by
    nlinarith [mul_pos (sub_pos.mpr p1) ht]
  have hx2 : Real.pi * tau ≤ 3.141593 * 6.266426e-24 := by
    nlinarith [mul_pos (sub_pos.mpr p2) ht]
  have hform : 2 * Real.pi * tau * e = (Real.pi * tau) * (2 * e) := by ring
  rw [hform]
  have hpt : 0 < Real.pi * tau := by linarith
  unfold h e
  have hx : 0 < Real.pi * tau * (2 * 1.602176634e-19) := mul_pos hpt (by norm_num)
  constructor
  · rw [lt_div_iff₀ hx]; nlinarith
  · rw [div_lt_iff₀ hx]; nlinarith

/-! ## The Fokker action in the static limit -/

/-- Each root of δ(c²(t₁−t₂)² − r²) has weight 1/(2cr); together 1/(cr). -/
theorem two_roots (cc r : ℝ) (hc : 0 < cc) (hr : 0 < r) :
    1 / (2 * cc * r) + 1 / (2 * cc * r) = 1 / (cc * r) := by
  have : cc * r ≠ 0 := mul_ne_zero hc.ne' hr.ne'
  have : cc ≠ 0 := hc.ne'
  have : r ≠ 0 := hr.ne'
  first | (field_simp; ring) | field_simp

/-- Static limit: −(e₁e₂/c) · c² · (1/(cr)) = −e₁e₂/r per unit time. -/
theorem static_fokker (e1 e2 cc r : ℝ) (hc : 0 < cc) (hr : 0 < r) :
    -(e1 * e2 / cc) * cc ^ 2 * (1 / (2 * cc * r) + 1 / (2 * cc * r)) = -(e1 * e2 / r) := by
  have h1 : cc ≠ 0 := hc.ne'
  have h2 : r ≠ 0 := hr.ne'
  first | (field_simp; ring) | field_simp

/-! ## Absorber -/

/-- If the total retarded and advanced fields cancel outside the matter
(`Rₒ + Rᵢ − Aₒ − Aᵢ = 0`), the half-sum of the others' fields is
`Rₒ + (Rᵢ − Aᵢ)/2`: the ordinary retarded field plus Dirac's reaction field. -/
theorem absorber_identity (Ro Ao Ri Ai : ℝ) (hAbs : Ro + Ri - Ao - Ai = 0) :
    (Ro + Ao) / 2 = Ro + (Ri - Ai) / 2 := by
  linarith

/-- Worked numbers: a unit retarded pulse from the source (Rᵢ = 1, Aᵢ = 0 after emission),
others' retarded field 0.3 and their advanced response 1.3: the half-sum is 0.8 = 0.3 + 1/2. -/
theorem absorber_numbers : ((0.3 : ℝ) + 1.3) / 2 = 0.3 + (1 - 0) / 2 := by norm_num

/-- −∇φ₋ contributes −1/(3c³) d⃛ and −(1/c)∂ₜA₋ contributes +1/c³ d⃛: together 2/(3c³). -/
theorem reaction_coefficient (cc : ℝ) (hc : 0 < cc) :
    -(1 / (3 * cc ^ 3)) + 1 / cc ^ 3 = 2 / (3 * cc ^ 3) := by
  have : cc ^ 3 ≠ 0 := pow_ne_zero 3 hc.ne'
  have : cc ≠ 0 := hc.ne'
  first | (field_simp; ring) | field_simp

/-! ## Runaway solution -/

theorem runaway (a0 τ t : ℝ) (hτ : 0 < τ) :
    HasDerivAt (fun s => a0 * Real.exp (s / τ)) (a0 * Real.exp (t / τ) / τ) t := by
  have h1 : HasDerivAt (fun s => s / τ) (1 / τ) t := by
    simpa using (hasDerivAt_id t).div_const τ
  have h2 := (h1.exp).const_mul a0
  convert h2 using 1
  ring

/-- So τ · a'(t) = a(t). -/
theorem runaway_equation (a0 τ t : ℝ) (hτ : 0 < τ) :
    τ * (a0 * Real.exp (t / τ) / τ) = a0 * Real.exp (t / τ) := by
  have : τ ≠ 0 := hτ.ne'
  first | (field_simp; ring) | field_simp

/-! ## Coulomb energy and self-energy -/

/-- e/(4π ε0 · 1 nm) in volts: the energy of two electrons 1 nm apart in eV. -/
theorem coulomb_1nm :
    1.4399 < e / (4 * Real.pi * eps0 * 1e-9) ∧ e / (4 * Real.pi * eps0 * 1e-9) < 1.4400 := by
  have k1 : 8.8541878188e-12 - 1.4e-21 ≤ eps0 := eps0_bar.1
  have k2 : eps0 ≤ 8.8541878188e-12 + 1.4e-21 := eps0_bar.2
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  have hpi : 0 < Real.pi := Real.pi_pos
  have he : 0 < eps0 := by linarith
  have x1 : 3.141592 * (8.8541878188e-12 - 1.4e-21) ≤ Real.pi * eps0 := by
    nlinarith [mul_pos (sub_pos.mpr p1) he]
  have x2 : Real.pi * eps0 ≤ 3.141593 * (8.8541878188e-12 + 1.4e-21) := by
    nlinarith [mul_pos (sub_pos.mpr p2) he]
  have hform : 4 * Real.pi * eps0 * 1e-9 = (Real.pi * eps0) * 4e-9 := by ring
  rw [hform]
  have hx : 0 < Real.pi * eps0 * 4e-9 := by positivity
  unfold e
  constructor
  · rw [lt_div_iff₀ hx]; nlinarith
  · rw [div_lt_iff₀ hx]; nlinarith

/-- A charged shell of radius a has self-energy e²/(8πε0 a); it equals
m c² = e²/(4πε0 r_e) exactly when a = r_e/2. -/
theorem self_energy_radius (k rr : ℝ) (hk : 0 < k) (hr : 0 < rr) :
    k / (2 * (rr / 2)) = k / rr := by
  have : rr ≠ 0 := hr.ne'
  first | (field_simp; ring) | field_simp

theorem half_re_value : 1.408970e-15 < rE / 2 ∧ rE / 2 < 1.408971e-15 := by
  have h1 : 2.8179403205e-15 - 1.3e-24 ≤ rE := rE_bar.1
  have h2 : rE ≤ 2.8179403205e-15 + 1.3e-24 := rE_bar.2
  constructor <;> linarith

end

end WikiPhysics.DirectActionElectrodynamics
