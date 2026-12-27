import WikiPhysics.Basic

/-!
# Supersymmetric quantum mechanics — על-סימטריה במכניקת הקוונטים

Units ħ = 2m = 1.

* `factor1`, `factor2`: the pointwise algebra of `A†A` and `AA†`, with ψ, ψ', ψ'', W, W' as numbers at a point;
* `partner_theorem`: for linear maps, `B(Aψ) = Eψ` implies `A(B(Aψ)) = E·Aψ`; `partner_nonzero`: if E ≠ 0 and ψ ≠ 0 then Aψ ≠ 0;
* `superalgebra`, `charge_squared`: the 2×2 matrix relations {Q, Q†} = diag(A†A, AA†) and Q² = 0 over any ring;
* `well_partner1`, `well_partner2`, `well_ground`: the square well and its partner 2/sin²x − 1 (energy 3 for sin²x);
* the reflectionless well is the case a = 1 of `pt_partner1`, `pt_partner2` (the partner is constant);
* `pt_partner1`, `pt_partner2`, `pt_shape`, `pt_levels`: Pöschl–Teller family (T stands for tanh x, S = 1 − T² for sech² x);
* `hydrogen1`, `hydrogen2`: Coulomb partners l and l + 1;
* `oscillator`: the partners x² ∓ 1 differ by 2; `swkb`: πE/2 = nπ gives E = 2n;
* `graphene_level`: E₁ = v√(2eħB) at 10 T through its square, 0.114–0.115 eV.

**No experimental axiom**: the article compares no measured value; the graphene number uses a rounded velocity 10⁶ m/s.
**Not checked:** normalisability and the completeness of the spectra, the Witten index, the SWKB statement for other
potentials, and the numerical value 0.562 for W = x².
-/

namespace WikiPhysics.SupersymmetricQM

open Real

noncomputable section

/-- `A†A ψ`: with φ = ψ' + Wψ and φ' = ψ'' + W'ψ + Wψ', `−φ' + Wφ = −ψ'' + (W² − W')ψ`. -/
theorem factor1 (p p1 p2 W W1 : ℝ) :
    -(p2 + W1 * p + W * p1) + W * (p1 + W * p) = -p2 + (W ^ 2 - W1) * p := by ring

theorem factor2 (p p1 p2 W W1 : ℝ) :
    (-p2 + W1 * p + W * p1) + W * (-p1 + W * p) = -p2 + (W ^ 2 + W1) * p := by ring

theorem partner_theorem {V : Type*} [AddCommGroup V] [Module ℝ V] (A B : V →ₗ[ℝ] V) (ψ : V) (E : ℝ)
    (h : B (A ψ) = E • ψ) : A (B (A ψ)) = E • A ψ := by
  rw [h, map_smul]

theorem partner_nonzero {V : Type*} [AddCommGroup V] [Module ℝ V] (A B : V →ₗ[ℝ] V) (ψ : V) (E : ℝ)
    (h : B (A ψ) = E • ψ) (hE : E ≠ 0) (hψ : ψ ≠ 0) : A ψ ≠ 0 := by
  intro h0
  rw [h0, map_zero] at h
  exact (smul_ne_zero hE hψ) h.symm

theorem superalgebra {R : Type*} [Ring R] (a b : R) :
    (!![0, 0; a, 0] : Matrix (Fin 2) (Fin 2) R) * !![0, b; 0, 0] + !![0, b; 0, 0] * !![0, 0; a, 0]
      = !![b * a, 0; 0, a * b] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem charge_squared {R : Type*} [Ring R] (a : R) :
    (!![0, 0; a, 0] : Matrix (Fin 2) (Fin 2) R) * !![0, 0; a, 0] = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-! ## Square well -/

theorem well_partner1 (x : ℝ) (hs : Real.sin x ≠ 0) :
    (Real.cos x / Real.sin x) ^ 2 - 1 / Real.sin x ^ 2 = -1 := by
  have h := Real.sin_sq_add_cos_sq x
  have h2 : Real.sin x ^ 2 ≠ 0 := pow_ne_zero 2 hs
  rw [div_pow, ← sub_div, div_eq_iff h2]; linarith

theorem well_partner2 (x : ℝ) (hs : Real.sin x ≠ 0) :
    (Real.cos x / Real.sin x) ^ 2 + 1 / Real.sin x ^ 2 = 2 / Real.sin x ^ 2 - 1 := by
  have h := well_partner1 x hs
  have e : 2 / Real.sin x ^ 2 = 1 / Real.sin x ^ 2 + 1 / Real.sin x ^ 2 := by ring
  rw [e]; linarith

/-- `ψ = sin² x`: `−ψ'' + (2/sin² x − 1)ψ = 3ψ`, using ψ'' = 2 cos² x − 2 sin² x. -/
theorem well_ground (x : ℝ) (hs : Real.sin x ≠ 0) :
    -(2 * Real.cos x ^ 2 - 2 * Real.sin x ^ 2) + (2 / Real.sin x ^ 2 - 1) * Real.sin x ^ 2 = 3 * Real.sin x ^ 2 := by
  have h := Real.sin_sq_add_cos_sq x
  have h2 : Real.sin x ^ 2 ≠ 0 := pow_ne_zero 2 hs
  rw [sub_mul, div_mul_cancel₀ _ h2]; linarith

theorem well_second_derivative (x : ℝ) :
    HasDerivAt (fun t => Real.sin t ^ 2) (2 * Real.sin x * Real.cos x) x ∧
    HasDerivAt (fun t => 2 * Real.sin t * Real.cos t) (2 * Real.cos x ^ 2 - 2 * Real.sin x ^ 2) x := by
  constructor
  · refine ((Real.hasDerivAt_sin x).pow 2).congr_deriv ?_
    norm_num
  · refine (((Real.hasDerivAt_sin x).const_mul 2).mul (Real.hasDerivAt_cos x)).congr_deriv ?_
    ring

/-! ## Pöschl–Teller: `W = a T`, `W' = a (1 − T²)` -/

theorem pt_partner1 (a T : ℝ) : (a * T) ^ 2 - a * (1 - T ^ 2) = a ^ 2 - a * (a + 1) * (1 - T ^ 2) := by ring

theorem pt_partner2 (a T : ℝ) : (a * T) ^ 2 + a * (1 - T ^ 2) = a ^ 2 - a * (a - 1) * (1 - T ^ 2) := by ring

theorem pt_shape (a S : ℝ) :
    a ^ 2 - a * (a - 1) * S = ((a - 1) ^ 2 - (a - 1) * ((a - 1) + 1) * S) + (a ^ 2 - (a - 1) ^ 2) := by ring

theorem pt_levels : (3 : ℝ) ^ 2 - (3 - 0) ^ 2 = 0 ∧ (3 : ℝ) ^ 2 - (3 - 1) ^ 2 = 5 ∧ (3 : ℝ) ^ 2 - (3 - 2) ^ 2 = 8 ∧
    (5 : ℝ) - 9 = -4 ∧ (8 : ℝ) - 9 = -1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-! ## Hydrogen: `W = 1/(2k) − k/r`, `W' = k/r²`, k = l + 1, written with u = 1/r -/

theorem hydrogen1 (k u : ℝ) (hk : k ≠ 0) :
    (1 / (2 * k) - k * u) ^ 2 - k * u ^ 2 = (k - 1) * k * u ^ 2 - u + 1 / (4 * k ^ 2) := by
  have e : (1 / (2 * k) - k * u) ^ 2 = 1 / (4 * k ^ 2) - (k / k) * u + k ^ 2 * u ^ 2 := by ring
  rw [e, div_self hk]; ring

theorem hydrogen2 (k u : ℝ) (hk : k ≠ 0) :
    (1 / (2 * k) - k * u) ^ 2 + k * u ^ 2 = k * (k + 1) * u ^ 2 - u + 1 / (4 * k ^ 2) := by
  have h := hydrogen1 k u hk
  linear_combination h

theorem oscillator (x : ℝ) : (x ^ 2 + 1) - (x ^ 2 - 1) = 2 := by ring

theorem swkb (E n : ℝ) (h : π * E / 2 = n * π) : E = 2 * n := by
  have hp := Real.pi_pos.ne'
  have : π * E = π * (2 * n) := by linarith
  exact mul_left_cancel₀ hp this

theorem graphene_level :
    (0.114 * 1.602176634e-19 : ℝ) ^ 2 < (1e6) ^ 2 * (2 * 1.602176634e-19 * 1.054571817e-34 * 10) ∧
    (1e6 : ℝ) ^ 2 * (2 * 1.602176634e-19 * 1.054571817e-34 * 10) < (0.115 * 1.602176634e-19) ^ 2 := by
  constructor <;> norm_num

end

end WikiPhysics.SupersymmetricQM
