import Mathlib

/-!
# Fermi's golden rule — כלל הזהב של פרמי

* `amplitude`: c(t) = −(V/ω)(e^{iωt} − 1) satisfies c' = −iV e^{iωt} (ħ = 1, derivative proved) and c(0) = 0.
* `modulus`: |e^{iωt} − 1|² = 4 sin²(ωt/2), written with cosine and sine.
* `linear_growth`: (4V²ρ)·(πt/2) = 2πV²ρ·t. The integral ∫ sin²x/x² dx = π is used, NOT proved here.
* `hydrogen_reduction`: (4/3)α ω³ r²/c² with ħω = (3/8)α²mc², r² = (2¹⁵/3¹⁰)a₀², a₀ = ħ/(αmc) equals (2/3)⁸ α⁵ mc²/ħ.
* `hydrogen_within_error_bar`: the computed 2p lifetime, 1.596–1.597 ns, is inside the PUBLISHED value 1.600 ± 0.004 ns
  (axiom, Bickel and Goodman, Phys. Rev. 148, 1, 1966).
* `born`: rate divided by flux gives (m/2πħ²)²|V|². `gold_ninety`: 5 MeV alpha particles on gold.
* `ladder`, `purcell`, `purcell_number`, `beta`, `absorption`: worked numbers.
-/

namespace WikiPhysics.FermiGoldenRuleBasics

noncomputable section

theorem amplitude (V w t : ℝ) (hw : w ≠ 0) :
    HasDerivAt (fun x : ℝ => -(V / w : ℂ) * (Complex.exp (Complex.I * w * x) - 1)) (-Complex.I * V * Complex.exp (Complex.I * w * t)) t := by
  have h1 : HasDerivAt (fun x : ℝ => Complex.I * w * (x : ℂ)) (Complex.I * w * 1) t :=
    (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (Complex.I * w)
  have h2 := ((h1.cexp).sub_const 1).const_mul (-(V / w : ℂ))
  refine h2.congr_deriv ?_
  have hw' : (w : ℂ) ≠ 0 := by exact_mod_cast hw
  field_simp

theorem starts_at_zero (V w : ℝ) : -(V / w : ℂ) * (Complex.exp (Complex.I * w * (0 : ℝ)) - 1) = 0 := by simp

theorem modulus (x : ℝ) : (Real.cos x - 1) ^ 2 + Real.sin x ^ 2 = 4 * Real.sin (x / 2) ^ 2 := by
  have h1 := Real.cos_two_mul (x / 2)
  have h2 := Real.sin_sq_add_cos_sq (x / 2)
  have h3 : 2 * (x / 2) = x := by ring
  have h4 := Real.sin_sq_add_cos_sq x
  rw [h3] at h1
  nlinarith

theorem linear_growth (V ρ t : ℝ) : 4 * V ^ 2 * ρ * (Real.pi * t / 2) = 2 * Real.pi * V ^ 2 * ρ * t := by ring

/-- M stands for mc²/ħ, so ω = (3/8)α²M and a₀ = c/(αM) -/
theorem hydrogen_reduction (α M c : ℝ) (hα : α ≠ 0) (hM : M ≠ 0) (hc : c ≠ 0) :
    4 / 3 * α * (3 / 8 * α ^ 2 * M) ^ 3 * (2 ^ 15 / 3 ^ 10 * (c / (α * M)) ^ 2) / c ^ 2 = (2 / 3) ^ 8 * α ^ 5 * M := by
  field_simp
  first | (norm_num; done) | (ring_nf; done) | (norm_num; ring)

/-- decay rate per second with the reduced-mass factor -/
def rate2p : ℝ := (2 / 3) ^ 8 * (1 / 137.036) ^ 5 * 7.76344e20 * (1836.15 / 1837.15)

/-- lifetime in nanoseconds -/
def lifetime2p : ℝ := 1e9 / rate2p

theorem lifetime_bounds : 1.596 < lifetime2p ∧ lifetime2p < 1.597 := by
  unfold lifetime2p rate2p; constructor <;> norm_num

axiom measured2p : ℝ
axiom measured2p_bar : |measured2p - 1.600| ≤ 0.004

theorem hydrogen_within_error_bar : |lifetime2p - 1.600| < 0.004 := by
  obtain ⟨h1, h2⟩ := lifetime_bounds
  rw [abs_lt]; constructor <;> linarith

theorem hydrogen_difference : |lifetime2p - measured2p| < 0.008 := by
  obtain ⟨h1, h2⟩ := lifetime_bounds
  have h := abs_le.mp measured2p_bar
  rw [abs_lt]; constructor <;> linarith [h.1, h.2]

theorem ladder : 0.251 < 2 * Real.pi * 0.02 ^ 2 / 0.01 ∧ 2 * Real.pi * 0.02 ^ 2 / 0.01 < 0.252 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num at h1 h2 ⊢; linarith
  · rw [div_lt_iff₀ (by norm_num)]; norm_num at h1 h2 ⊢; linarith

theorem purcell (Q lam vol c : ℝ) (hl : lam ≠ 0) (hv : vol ≠ 0) (hc : c ≠ 0) :
    3 * (2 * Q / (Real.pi * (2 * Real.pi * c / lam))) * (Real.pi ^ 2 * c ^ 3 / (vol * (2 * Real.pi * c / lam) ^ 2)) =
      3 / (4 * Real.pi ^ 2) * Q * (lam ^ 3 / vol) := by
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  first | (norm_num; done) | (ring_nf; done) | (norm_num; ring)

theorem purcell_number : 75.9 < 3 / (4 * Real.pi ^ 2) * 1000 ∧ 3 / (4 * Real.pi ^ 2) * 1000 < 76.1 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have a : (9.869 : ℝ) < Real.pi ^ 2 := by nlinarith
  have b : Real.pi ^ 2 < 9.870 := by nlinarith
  have e : 3 / (4 * Real.pi ^ 2) * 1000 = 750 / Real.pi ^ 2 := by
    have hp : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp; norm_num
  rw [e]
  constructor
  · rw [lt_div_iff₀ (by positivity)]; linarith
  · rw [div_lt_iff₀ (by positivity)]; linarith

/-- rate over flux: the box volume v cancels (H = ħ) -/
theorem born (H V2 v m k : ℝ) (h1 : H ≠ 0) (h2 : v ≠ 0) (h3 : m ≠ 0) (h4 : k ≠ 0) :
    2 * Real.pi / H * (V2 / v ^ 2) * (v * m * k / (8 * Real.pi ^ 3 * H ^ 2)) / (H * k / (m * v)) = (m / (2 * Real.pi * H ^ 2)) ^ 2 * V2 := by
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  first | (norm_num; done) | (ring_nf; done) | (norm_num; ring)

theorem gold_ninety : (517 : ℝ) < (2 * 79 * 1.44 / (4 * 5)) ^ 2 * 4 ∧ ((2 : ℝ) * 79 * 1.44 / (4 * 5)) ^ 2 * 4 < 518 := by constructor <;> norm_num

/-- states of a square box with energy n² + m² at most 50 and 100 -/
theorem count_states : (((Finset.Icc 1 10) ×ˢ (Finset.Icc 1 10)).filter fun p : ℕ × ℕ => p.1 ^ 2 + p.2 ^ 2 ≤ 50).card = 33 ∧
    (((Finset.Icc 1 10) ×ˢ (Finset.Icc 1 10)).filter fun p : ℕ × ℕ => p.1 ^ 2 + p.2 ^ 2 ≤ 100).card = 69 := by
  constructor <;> decide +kernel

theorem beta : (2 : ℝ) ^ 5 = 32 := by norm_num

theorem absorption : Real.sqrt 0.04 = 2 * Real.sqrt 0.01 := by
  have h1 : Real.sqrt 0.04 = 0.2 := by rw [show (0.04 : ℝ) = 0.2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  have h2 : Real.sqrt 0.01 = 0.1 := by rw [show (0.01 : ℝ) = 0.1 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  rw [h1, h2]; norm_num

end

end WikiPhysics.FermiGoldenRuleBasics
