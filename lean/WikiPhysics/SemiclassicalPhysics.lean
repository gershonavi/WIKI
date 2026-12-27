import WikiPhysics.Basic

/-!
# Semiclassical physics (פיזיקה חצי-קלאסית)

* Planck's mean energy never exceeds the classical `kT` and approaches it for small `x`.
* The WKB orders: `S₀' = p`, `S₁' = −p'/2p` solve the first two orders of `S'² − iħS'' = p²`.
* Quantisation: the harmonic oscillator; the quartic levels; a neutron bouncing in gravity.
* Correspondence ratio for hydrogen, loop counting, de Haas–van Alphen and Hawking numbers.

**Experimental axiom**: the first critical height of bouncing neutrons, `12.2 ± 1.8 (syst) ± 0.7 (stat) μm`
(Nesvizhevsky et al. 2005). The bar ±1.93 used here is the published pair added in quadrature.
The semiclassical height is proved to lie inside it. The phase shifts (½ and ¼) and the integral 2.472 of the
quartic potential are taken as given; the exact quartic levels come from a numerical solution outside Lean.
-/

namespace WikiPhysics.SemiclassicalPhysics

open Real

noncomputable section

/-! ## Planck and Rayleigh–Jeans -/

theorem planck_below_classical (x : ℝ) (hx : 0 < x) : x / (Real.exp x - 1) < 1 := by
  have h := Real.add_one_lt_exp hx.ne'
  rw [div_lt_one (by linarith)]; linarith
/-- for `0 < x ≤ 1` the deviation from the classical value is at most `x` -/
theorem planck_near_classical (x : ℝ) (hx : 0 < x) (h1 : x ≤ 1) : 1 - x ≤ x / (Real.exp x - 1) := by
  have h := Real.add_one_lt_exp hx.ne'
  have hp : 0 < Real.exp x - 1 := by linarith
  rw [le_div_iff₀ hp]
  have h2 : Real.exp x * (1 - x) ≤ 1 := by
    have h3 := Real.add_one_le_exp (-x)
    have h4 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos x]
  nlinarith
theorem radio : |h * 1e9 / (kB * 300) - 1.6e-4| < 0.001e-4 := by
  unfold h kB; rw [abs_lt]; constructor <;> norm_num
theorem green : |h * 6e14 / (kB * 5800) - 4.965| < 0.001 := by
  unfold h kB; rw [abs_lt]; constructor <;> norm_num

/-! ## WKB -/

/-- first order: `2 S₀' S₁' + S₀'' = 0` with `S₀' = p`, `S₀'' = p'` -/
theorem wkb_first (p p' : ℝ) (hp : p ≠ 0) : 2 * p * (-(p' / (2 * p))) + p' = 0 := by
  field_simp; ring
theorem wkb_log (p : ℝ → ℝ) (x p' : ℝ) (h : HasDerivAt p p' x) (hp : p x ≠ 0) :
    HasDerivAt (fun s => -(1 / 2) * Real.log (p s)) (-(p' / (2 * p x))) x := by
  have h1 := (h.log hp).const_mul (-(1 / 2) : ℝ)
  convert h1 using 1
  field_simp
/-- the validity parameter is exactly 1 for hydrogen at the Bohr radius -/
theorem hydrogen_parameter (m hb a : ℝ) (hm : m ≠ 0) (hh : hb ≠ 0) (ha : a ≠ 0) :
    m * hb * (hb ^ 2 / (m * a ^ 3)) / (hb / a) ^ 3 = 1 := by
  field_simp
theorem beam_parameter : |(9.109e-31 : ℝ) * 1.0546e-34 * 1.602e-14 / (5.402e-25) ^ 3 - 1e-5| < 0.1e-5 := by
  rw [abs_lt]; constructor <;> norm_num

/-! ## Quantisation -/

theorem oscillator (E w hb n : ℝ) (hw : w ≠ 0) (h : 2 * π * E / w = 2 * π * hb * (n + 1 / 2)) :
    E = hb * w * (n + 1 / 2) := by
  have hp := Real.pi_pos
  rw [div_eq_iff hw] at h
  have : 2 * π * E = 2 * π * (hb * w * (n + 1 / 2)) := by linarith
  exact mul_left_cancel₀ (by positivity) this

/-- quartic level `E^(3/4) = π(n+½)/2.472`, i.e. `E³ = (π(n+½)/2.472)⁴`; ground state 0.546 -/
theorem quartic_ground (E : ℝ) (hE : 0 < E) (h : E ^ 3 = (π * (1 / 2) / 2.472) ^ 4) : 0.545 < E ∧ E < 0.548 := by
  have h1 : (3.1415 : ℝ) < π := Real.pi_gt_d4
  have h2 : π < (3.1416 : ℝ) := Real.pi_lt_d4
  have b1 : (3.1415 * (1 / 2) / 2.472 : ℝ) < π * (1 / 2) / 2.472 :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_right h1 (by norm_num)) (by norm_num)
  have b2 : π * (1 / 2) / 2.472 < (3.1416 * (1 / 2) / 2.472 : ℝ) :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_right h2 (by norm_num)) (by norm_num)
  have a1 : (0.545 : ℝ) ^ 3 < E ^ 3 := by
    rw [h]
    have : (3.1415 * (1 / 2) / 2.472 : ℝ) ^ 4 < (π * (1 / 2) / 2.472) ^ 4 :=
      pow_lt_pow_left₀ b1 (by norm_num) (by norm_num)
    refine lt_trans ?_ this
    norm_num
  have a2 : E ^ 3 < (0.548 : ℝ) ^ 3 := by
    rw [h]
    have : (π * (1 / 2) / 2.472) ^ 4 < (3.1416 * (1 / 2) / 2.472 : ℝ) ^ 4 :=
      pow_lt_pow_left₀ b2 (by positivity) (by norm_num)
    refine lt_trans this ?_
    norm_num
  exact ⟨lt_of_pow_lt_pow_left₀ 3 hE.le a1, lt_of_pow_lt_pow_left₀ 3 (by norm_num) a2⟩

/-! ## Bouncing neutrons -/

axiom z1 : ℝ
/-- micrometres; ±1.93 = 1.8 and 0.7 in quadrature -/
axiom z1_bar : (pm 12.2 1.93).mem z1

/-- `ℓ³ = ħ²/(2m²g)` in μm³, with `ħ = 1.05457e-34`, `m = 1.67493e-27`, `g = 9.81` -/
def ell3 : ℝ := (1.05457e-34) ^ 2 / (2 * (1.67493e-27) ^ 2 * 9.81) * 1e18
theorem ell_value (l : ℝ) (hl : 0 < l) (h : l ^ 3 = ell3) : 5.86 < l ∧ l < 5.88 := by
  have a1 : (5.86 : ℝ) ^ 3 < l ^ 3 := by rw [h]; unfold ell3; norm_num
  have a2 : l ^ 3 < (5.88 : ℝ) ^ 3 := by rw [h]; unfold ell3; norm_num
  exact ⟨lt_of_pow_lt_pow_left₀ 3 hl.le a1, lt_of_pow_lt_pow_left₀ 3 (by norm_num) a2⟩
theorem lam_value (s : ℝ) (hs : 0 < s) (h : s ^ 3 = (9 * π / 8) ^ 2) : 2.32 < s ∧ s < 2.321 := by
  have h1 := Real.pi_gt_d4; have h2 := Real.pi_lt_d4
  norm_num at h1 h2
  have a1 : (2.32 : ℝ) ^ 3 < s ^ 3 := by rw [h]; norm_num; nlinarith
  have a2 : s ^ 3 < (2.321 : ℝ) ^ 3 := by rw [h]; norm_num; nlinarith
  exact ⟨lt_of_pow_lt_pow_left₀ 3 hs.le a1, lt_of_pow_lt_pow_left₀ 3 (by norm_num) a2⟩
theorem bouncing_neutron_within_error_bar (l s : ℝ) (hl : 0 < l) (hs : 0 < s)
    (h1 : l ^ 3 = ell3) (h2 : s ^ 3 = (9 * π / 8) ^ 2) : (pm 12.2 1.93).mem (s * l) := by
  have a := ell_value l hl h1
  have b := lam_value s hs h2
  constructor
  · show (12.2 : ℝ) - 1.93 ≤ s * l
    nlinarith [a.1, b.1]
  · show s * l ≤ (12.2 : ℝ) + 1.93
    nlinarith [a.2, b.2, a.1, b.1]
/-- semiclassical 2.3203 against the exact Airy zero 2.3381 -/
theorem airy_error : |(2.3203 : ℝ) / 2.3381 - 1| < 0.008 := by rw [abs_lt]; constructor <;> norm_num

/-! ## Correspondence, loops, numbers -/

theorem correspondence (n : ℝ) (h0 : n ≠ 0) (h1 : n - 1 ≠ 0) :
    (1 / (n - 1) ^ 2 - 1 / n ^ 2) / (2 / n ^ 3) = n * (2 * n - 1) / (2 * (n - 1) ^ 2) := by
  field_simp; ring
def corr (n : ℝ) : ℝ := n * (2 * n - 1) / (2 * (n - 1) ^ 2)
theorem corr_values : corr 2 = 3 ∧ |corr 10 - 1.17| < 0.005 ∧ |corr 100 - 1.015| < 0.001 := by
  unfold corr
  refine ⟨by norm_num, ?_, ?_⟩ <;> rw [abs_lt] <;> constructor <;> norm_num
theorem loops (I V L : ℤ) (h : L = I - V + 1) : I - V = L - 1 := by omega
theorem gold : |(1.0546e-34 : ℝ) * (1.21e10) ^ 2 / (2 * 1.602e-19) - 48200| < 100 := by
  rw [abs_lt]; constructor <;> norm_num
/-- Hawking temperature of one solar mass, in nanokelvin -/
def hawking : ℝ := 1.05457e-34 * 299792458 ^ 3 / (8 * π * 6.6743e-11 * 1.98841e30 * 1.380649e-23) * 1e9
theorem hawking_value : 61 < hawking ∧ hawking < 62.5 := by
  have h1 := Real.pi_gt_d4; have h2 := Real.pi_lt_d4
  norm_num at h1 h2
  have hp := Real.pi_pos
  have e : hawking = (1.05457e-34 * 299792458 ^ 3 / (8 * 6.6743e-11 * 1.98841e30 * 1.380649e-23) * 1e9) / π := by
    unfold hawking; field_simp
  rw [e]
  constructor
  · rw [lt_div_iff₀ hp]
    have : 61 * π < 61 * 3.1416 := by linarith
    refine lt_trans this ?_
    norm_num
  · rw [div_lt_iff₀ hp]
    have : 62.5 * 3.1415 < 62.5 * π := by linarith
    refine lt_trans ?_ this
    norm_num

end

end WikiPhysics.SemiclassicalPhysics
