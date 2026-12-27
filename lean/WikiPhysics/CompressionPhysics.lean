import WikiPhysics.Basic

/-!
# Compression in physics (דחיסה)

**Experimental axiom:** the bulk modulus of tungsten, `310 ± 5 GPa`. The value is the usual
tabulated one, quoted from memory, and the bar is **ours**.
* `tungsten_within_error_bar`: `B = E/(3(1 − 2ν))` with the tabulated `E = 411 GPa`, `ν = 0.28`
  lies in the bar;
* `naive_outside_error_bar`: the estimate `E/3`, which neglects the sideways expansion, does not.

Exact checks:
* `bulk_from_young`: three equal pressures, each giving `−p/E` along its axis and `+νp/E` across,
  produce the volume strain `−3(1 − 2ν)p/E`;
* `volume_uniaxial`: the exact volume ratio `(1 − ε)(1 + νε)²` differs from `1 − (1 − 2ν)ε` only by
  terms of second order;
* `column_example`: the concrete column: 10 MPa, strain 1/3000, shortening 1 mm;
* `max_shear`: `σ sin θ cos θ ≤ σ/2`;
* `buckling_mode`: `sin (π x/L)` satisfies the column equation when `P = π² E I/L²`;
* `ruler_example`: the steel ruler buckles at a force between 45 and 46 N;
* `stone_height`: 200 MPa/(2700·9.81) is between 7500 and 7600 m;
* `diesel_ratio`: a positive `x` with `x⁵ = 18²` (so `x = 18^0.4`) lies between 3.17 and 3.18, hence
  the final temperature `300x` lies between 951 and 954 K;
* `otto`: `x⁵ = 10²` gives an efficiency `1 − 1/x` between 0.60 and 0.61;
* `kaluza_klein`: `ħc/R` for `R = 10⁻¹⁸ m` is about 197 GeV.

Not checked: the adiabatic law itself, real-gas behaviour, and the figure.
-/

namespace WikiPhysics.CompressionPhysics

open WikiPhysics

axiom bulkW : ℝ
axiom bulkW_measured : (pm 310 5).mem bulkW

noncomputable def bulk (E nu : ℝ) : ℝ := E / (3 * (1 - 2 * nu))

theorem tungsten_within_error_bar : (pm 310 5).mem (bulk 411 0.28) := by
  unfold bulk
  constructor
  · show (310 : ℝ) - 5 ≤ 411 / (3 * (1 - 2 * 0.28)); norm_num
  · show 411 / (3 * (1 - 2 * 0.28)) ≤ (310 : ℝ) + 5; norm_num

theorem naive_outside_error_bar : (411 / 3 : ℝ) < bulkW := by
  obtain ⟨h1, _⟩ := bulkW_measured
  have h1' : (310 : ℝ) - 5 ≤ bulkW := h1
  linarith

theorem bulk_from_young (E nu p : ℝ) :
    3 * (-p / E + nu * p / E + nu * p / E) = -(3 * (1 - 2 * nu) * p / E) := by ring

theorem volume_uniaxial (e nu : ℝ) :
    (1 - e) * (1 + nu * e) ^ 2 = 1 - (1 - 2 * nu) * e + e ^ 2 * (nu ^ 2 - 2 * nu - nu ^ 2 * e) := by ring

theorem column_example : (900000 / (0.3 * 0.3) : ℝ) = 10000000 ∧
    (10000000 / 30000000000 * 3 : ℝ) = 0.001 := by
  constructor <;> norm_num

theorem max_shear (s t : ℝ) (hs : 0 ≤ s) : s * (Real.sin t * Real.cos t) ≤ s / 2 := by
  have h : Real.sin t * Real.cos t ≤ 1 / 2 := by
    nlinarith [sq_nonneg (Real.sin t - Real.cos t), Real.sin_sq_add_cos_sq t]
  nlinarith

/-- `y = sin (k x)` has `y'' = −k² y`; here the second derivative is written out as the derivative
of `k cos (k x)`. -/
theorem buckling_mode (k x : ℝ) :
    HasDerivAt (fun u => Real.sin (k * u)) (k * Real.cos (k * x)) x ∧
    HasDerivAt (fun u => k * Real.cos (k * u)) (-(k ^ 2 * Real.sin (k * x))) x := by
  have h0 : HasDerivAt (fun u : ℝ => k * u) k x := by
    simpa using (hasDerivAt_id x).const_mul k
  constructor
  · have h := h0.sin
    convert h using 1
    ring
  · have h := h0.cos.const_mul k
    convert h using 1
    ring

theorem critical_load (E I L : ℝ) (hE : E ≠ 0) (hI : I ≠ 0) (hL : L ≠ 0) :
    (Real.pi / L) ^ 2 * (E * I) = Real.pi ^ 2 * E * I / L ^ 2 := by
  first | (field_simp; ring) | field_simp

theorem ruler_example :
    (45 : ℝ) < Real.pi ^ 2 * (200000000000 * (0.025 * 0.001 ^ 3 / 12)) / 0.3 ^ 2 ∧
    Real.pi ^ 2 * (200000000000 * (0.025 * 0.001 ^ 3 / 12)) / 0.3 ^ 2 < (46 : ℝ) := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have h3 : (9.86 : ℝ) < Real.pi ^ 2 := by nlinarith
  have h4 : Real.pi ^ 2 < (9.88 : ℝ) := by nlinarith
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith

theorem stone_height : (7500 : ℝ) < 200000000 / (2700 * 9.81) ∧
    200000000 / (2700 * 9.81) < (7600 : ℝ) := by
  constructor <;> norm_num

theorem diesel_ratio (x : ℝ) (hx : 0 < x) (h : x ^ 5 = 18 ^ 2) :
    (951 : ℝ) < 300 * x ∧ 300 * x < (954 : ℝ) := by
  have h1 : (3.17 : ℝ) < x := by
    by_contra hc
    have hc' : x ≤ 3.17 := not_lt.mp hc
    have : x ^ 5 ≤ (3.17 : ℝ) ^ 5 := pow_le_pow_left₀ hx.le hc' 5
    rw [h] at this; norm_num at this
  have h2 : x < (3.18 : ℝ) := by
    by_contra hc
    have hc' : (3.18 : ℝ) ≤ x := not_lt.mp hc
    have : (3.18 : ℝ) ^ 5 ≤ x ^ 5 := pow_le_pow_left₀ (by norm_num) hc' 5
    rw [h] at this; norm_num at this
  constructor <;> linarith

theorem otto (x : ℝ) (hx : 0 < x) (h : x ^ 5 = 10 ^ 2) :
    (0.60 : ℝ) < 1 - 1 / x ∧ 1 - 1 / x < (0.61 : ℝ) := by
  have h1 : (2.51 : ℝ) < x := by
    by_contra hc
    have hc' : x ≤ 2.51 := not_lt.mp hc
    have : x ^ 5 ≤ (2.51 : ℝ) ^ 5 := pow_le_pow_left₀ hx.le hc' 5
    rw [h] at this; norm_num at this
  have h2 : x < (2.52 : ℝ) := by
    by_contra hc
    have hc' : (2.52 : ℝ) ≤ x := not_lt.mp hc
    have : (2.52 : ℝ) ^ 5 ≤ x ^ 5 := pow_le_pow_left₀ (by norm_num) hc' 5
    rw [h] at this; norm_num at this
  have a : 1 / x < (0.40 : ℝ) := by rw [div_lt_iff₀ hx]; linarith
  have b : (0.39 : ℝ) < 1 / x := by rw [lt_div_iff₀ hx]; linarith
  constructor <;> linarith

/-- `ħc = 197.327 MeV fm`; `R = 10⁻¹⁸ m = 10⁻³ fm`; result in MeV. -/
theorem kaluza_klein : (197000 : ℝ) < 197.327 / 0.001 ∧ 197.327 / 0.001 < (198000 : ℝ) := by
  constructor <;> norm_num

end WikiPhysics.CompressionPhysics
