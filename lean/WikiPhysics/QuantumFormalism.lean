import WikiPhysics.Basic

/-!
# Mathematical formulation of quantum mechanics (הניסוח המתמטי של מכניקת הקוונטים)

Checks of the derivations and worked numbers in the article.

Exact statements:
* `no_finite_ccr`: no `n × n` complex matrices satisfy `XP - PX = c·1` with `c ≠ 0` (trace argument);
* `pauli_commutator`: `σx σy - σy σx = 2i σz`; `pauli_squares`;
* `spin_uncertainty`: `(1-x²)(1-y²) ≥ z²` for `x²+y²+z² = 1`;
* `rabi_solves`: the two real amplitudes `cos(Ωt/2)`, `sin(Ωt/2)` satisfy the Schrödinger equation of the
  example, and `rabi_norm`: total probability is one;
* `bell_not_product`: `(|00⟩+|11⟩)/√2` is not a product state (only `ac = bd ≠ 0`, `ad = bc = 0` is used);
* `mixtures_equal`: the two half-half mixtures give the same density matrix;
* `trine_sum`: the coefficients of the three-outcome POVM add up to the identity;
* `three_slit_zero`: Sorkin's three-slit combination vanishes identically for the square of the modulus.

Numbers: `cos² 30° = 3/4`, `2^300 > 10^90`, the cubic law gives `κ = 1/3`.

Experiment (one axiom):
* `kappa` with `kappa_bar`: normalised three-slit term. Sinha et al. (2010) report a result compatible with
  zero at the level of about one per cent; the bar `0 ± 0.02` is **ours**, chosen a little wider, and the
  published value and uncertainty are not reproduced here.
* `born_within_error_bar`: Born's rule gives 0; `cubic_outside_error_bar`: `|ψ|³` gives 1/3, excluded.

Not checked here: the general Robertson inequality, the Stone–von Neumann and Gleason theorems and
the questions about domains of unbounded operators.
-/

namespace WikiPhysics.QuantumFormalism

noncomputable section

theorem no_finite_ccr {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (X P : Matrix n n ℂ) (c0 : ℂ) (hc : c0 ≠ 0) :
    X * P - P * X ≠ c0 • (1 : Matrix n n ℂ) := by
  intro h
  have h2 := congrArg Matrix.trace h
  rw [Matrix.trace_sub, Matrix.trace_mul_comm X P, sub_self, Matrix.trace_smul, Matrix.trace_one,
    smul_eq_mul] at h2
  have hcard : (Fintype.card n : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  exact (mul_ne_zero hc hcard) h2.symm

def sx : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
def sy : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]
def sz : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

theorem pauli_commutator : sx * sy - sy * sx = (2 * Complex.I) • sz := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sx, sy, sz, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem pauli_squares : sx * sx = 1 ∧ sz * sz = 1 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [sx, sz, Matrix.mul_apply, Fin.sum_univ_two]

theorem spin_uncertainty (x y z : ℝ) (h : x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    z ^ 2 ≤ (1 - x ^ 2) * (1 - y ^ 2) := by
  nlinarith [mul_nonneg (sq_nonneg x) (sq_nonneg y)]

/-! ## Rabi oscillation: `ψ = u|0⟩ - i v|1⟩`, so `u' = -(Ω/2) v`, `v' = (Ω/2) u`. -/

theorem rabi_solves (w t : ℝ) :
    HasDerivAt (fun s => Real.cos (w / 2 * s)) (-(w / 2) * Real.sin (w / 2 * t)) t ∧
    HasDerivAt (fun s => Real.sin (w / 2 * s)) (w / 2 * Real.cos (w / 2 * t)) t := by
  have h : HasDerivAt (fun s : ℝ => w / 2 * s) (w / 2) t := by
    simpa using (hasDerivAt_id t).const_mul (w / 2)
  constructor
  · refine h.cos.congr_deriv ?_
    ring
  · refine h.sin.congr_deriv ?_
    ring

theorem rabi_norm (w t : ℝ) : Real.cos (w / 2 * t) ^ 2 + Real.sin (w / 2 * t) ^ 2 = 1 :=
  Real.cos_sq_add_sin_sq _

theorem born_60 : Real.cos (Real.pi / 6) ^ 2 = 3 / 4 := by
  rw [Real.cos_pi_div_six, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem bell_not_product (a b c1 d r : ℂ) (hr : r ≠ 0) (h1 : a * c1 = r) (h2 : b * d = r)
    (h3 : a * d = 0) (h4 : b * c1 = 0) : False := by
  have h : r * r = 0 := by
    calc r * r = (a * c1) * (b * d) := by rw [h1, h2]
      _ = (a * d) * (b * c1) := by ring
      _ = 0 := by rw [h3, h4, mul_zero]
  exact (mul_ne_zero hr hr) h

/-- Mixture of `|0⟩,|1⟩` against mixture of `(|0⟩±|1⟩)/√2`. -/
theorem mixtures_equal :
    (1 / 2 : ℝ) • !![(1 : ℝ), 0; 0, 0] + (1 / 2 : ℝ) • !![(0 : ℝ), 0; 0, 1]
      = (1 / 2 : ℝ) • !![(1 / 2 : ℝ), 1 / 2; 1 / 2, 1 / 2]
        + (1 / 2 : ℝ) • !![(1 / 2 : ℝ), -(1 / 2); -(1 / 2), 1 / 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- Coefficients of `1`, `σz`, `σx` in the sum of the three trine effects. -/
theorem trine_sum (s : ℝ) :
    (1 / 3 + 1 / 3 + 1 / 3 : ℝ) = 1 ∧ (1 / 3 * 1 + 1 / 3 * (-1 / 2) + 1 / 3 * (-1 / 2) : ℝ) = 0 ∧
      1 / 3 * 0 + 1 / 3 * (s / 2) + 1 / 3 * (-(s / 2)) = 0 := by
  refine ⟨by norm_num, by norm_num, by ring⟩

theorem trine_angle : Real.cos (2 * (Real.pi / 3)) = -1 / 2 := by
  rw [Real.cos_two_mul, Real.cos_pi_div_three]
  norm_num

/-- `2^300`, written as `(2^100)^3`. -/
theorem hilbert_300 : (10 : ℝ) ^ 90 < (2 ^ 100) ^ 3 := by norm_num

/-! ## Three slits -/

theorem three_slit_zero (a b c1 : ℂ) :
    Complex.normSq (a + b + c1) - Complex.normSq (a + b) - Complex.normSq (b + c1)
      - Complex.normSq (c1 + a) + Complex.normSq a + Complex.normSq b + Complex.normSq c1 = 0 := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im]
  ring

/-- `κ` for equal amplitudes and probability `|ψ|^p`, `p` a natural number. -/
def kappaOf (p : ℕ) : ℝ := (3 ^ p - 3 * 2 ^ p + 3) / (3 * (2 ^ p - 2))

/-- Measured normalised three-slit term. -/
axiom kappa : ℝ
/-- Our bar, see the header. -/
axiom kappa_bar : (pm 0 0.02).mem kappa

theorem kappa_born : kappaOf 2 = 0 := by unfold kappaOf; norm_num
theorem kappa_cubic : kappaOf 3 = 1 / 3 := by unfold kappaOf; norm_num

theorem born_within_error_bar : (pm 0 0.02).mem (kappaOf 2) := by
  rw [kappa_born]
  constructor
  · show (0 - 0.02 : ℝ) ≤ 0; norm_num
  · show (0 : ℝ) ≤ 0 + 0.02; norm_num

theorem cubic_outside_error_bar : kappa < kappaOf 3 := by
  have h : kappa ≤ (0 + 0.02 : ℝ) := kappa_bar.2
  rw [kappa_cubic]
  linarith

end

end WikiPhysics.QuantumFormalism
