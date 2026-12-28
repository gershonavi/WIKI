import WikiPhysics.Basic

/-!
# Atiyah-Singer index theorem (משפט האינדקס של אטיה–זינגר)

The theorem itself is **not** proved here. Exact statements about its finite and explicit cases:
* `index_finite`: for a linear map between finite-dimensional spaces, dim ker - dim coker = dim V - dim W
  (the rank drops out);
* `paired`: a non-zero level of `D†D` has a partner in `D D†` with the same eigenvalue;
* `annulus`: the density `s^k exp(-b s)` of a zero mode (s = r²) is stationary at `s = k/b`;
* `gauss_bonnet_sphere`: `(1/2π)(1/R²)(4πR²) = 2`; `zero_modes`: 10 T over 1 µm² gives 2418 flux quanta.

Experiment (axiom with the published bar, Janssen et al., NJP 13, 093026, 2011):
* `hall`: relative difference between the ν = 2 plateaus of GaAs and graphene, (-4.7 ± 8.6)e-11.
* `equal_within_error_bar`: zero lies in the bar; `integer_step`: a change of ν from 2 to 4 (an ordinary level without the
  zero mode) would change the resistance by a factor 2, which is excluded.
-/

namespace WikiPhysics.AtiyahSingerIndex

noncomputable section

open Module

theorem index_finite {V W : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] (f : V →ₗ[ℝ] W) :
    (finrank ℝ (LinearMap.ker f) : ℤ) - (finrank ℝ W - finrank ℝ (LinearMap.range f)) =
      finrank ℝ V - finrank ℝ W := by
  have h := LinearMap.finrank_range_add_finrank_ker f
  have h2 : (finrank ℝ (LinearMap.range f) : ℤ) + finrank ℝ (LinearMap.ker f) = finrank ℝ V := by
    exact_mod_cast h
  linarith

/-- `Dd` plays the role of the adjoint; only composition is used -/
theorem paired {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (D : V →ₗ[ℝ] W) (Dd : W →ₗ[ℝ] V) (v : V) (l : ℝ) (h : Dd (D v) = l • v) :
    D (Dd (D v)) = l • D v := by
  rw [h, map_smul]

/-- logarithm of the density, `k ln s - b s`, is stationary at `s = k/b` (`s = r²`, `b = eB/2ħ`) -/
theorem annulus (k b : ℝ) (hk : 0 < k) (hb : 0 < b) :
    HasDerivAt (fun s => k * Real.log s - b * s) 0 (k / b) := by
  have hs : k / b ≠ 0 := (div_pos hk hb).ne'
  have h1 := (Real.hasDerivAt_log hs).const_mul k
  have h2 := (hasDerivAt_id (k / b)).const_mul b
  have h := h1.sub h2
  convert h using 1
  have := hk.ne'
  have := hb.ne'
  field_simp
  ring

theorem gauss_bonnet_sphere (R : ℝ) (hR : R ≠ 0) :
    1 / (2 * Real.pi) * (1 / R ^ 2) * (4 * Real.pi * R ^ 2) = 2 := by
  have := Real.pi_ne_zero
  field_simp
  norm_num

/-- `Φ/Φ₀ = B A e / h` for 10 T and 1e-12 m² -/
theorem zero_modes : (2417 : ℝ) < 10 * 1e-12 * e / h ∧ 10 * 1e-12 * e / h < (2419 : ℝ) := by
  unfold e h
  constructor <;> norm_num

/-- `h/(2e²)` in ohm -/
theorem plateau : (12906.4 : ℝ) < h / (2 * e ^ 2) ∧ h / (2 * e ^ 2) < (12906.5 : ℝ) := by
  unfold e h
  constructor <;> norm_num

/-! ## Graphene -/

axiom hall : ℝ
axiom hall_bar : (pm (-4.7e-11) 8.6e-11).mem hall

theorem equal_within_error_bar : (pm (-4.7e-11) 8.6e-11).mem (0 : ℝ) := by
  constructor <;> norm_num [pm]

/-- without the zero mode the first plateau would be at ν = 4: relative difference 1/2 -/
theorem integer_step : hall < (2 - 1) / 2 := by
  have h2 : hall ≤ (-4.7e-11 + 8.6e-11 : ℝ) := hall_bar.2
  norm_num at h2
  linarith

end

end WikiPhysics.AtiyahSingerIndex
