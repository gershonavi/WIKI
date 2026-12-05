import WikiPhysics.Basic

/-!
# העיקרון הקוסמולוגי — consequences that can be checked

* A linear velocity field `v = H r` looks the same from every galaxy:
  `H·r − H·r_B = H·(r − r_B)` — the Hubble law is the only homogeneous, isotropic expansion.
* Homogeneity scale `260/h Mpc` with `h = 0.674`: about 386 Mpc.
* CMB dipole: solar velocity `v = 369.82 ± 0.11 km/s` (axiom, Planck 2018) and
  `T₀ = 2.72548 K` give `ΔT = T₀ v/c ≈ 3.3621 mK`, consistent with the measured amplitude
  `3.36208 ± 0.00099 mK`.
-/

namespace WikiPhysics.CosmologicalPrinciple
open WikiPhysics

/-- Hubble flow seen from galaxy B is again a Hubble flow with the same `H`. -/
theorem hubble_flow_from_B {V : Type*} [AddCommGroup V] [Module ℝ V] (H : ℝ) (r rB : V) :
    H • r - H • rB = H • (r - rB) := (smul_sub H r rB).symm

/-- Any other law, e.g. `v = H r + w` with a constant `w`, looks the same from B as well — but a
constant bulk flow `w` singles out a direction, so isotropy forces `w = 0`. Here: the relative
velocity does not depend on `w`. -/
theorem bulk_flow_cancels {V : Type*} [AddCommGroup V] [Module ℝ V] (H : ℝ) (r rB w : V) :
    (H • r + w) - (H • rB + w) = H • (r - rB) := by
  rw [smul_sub]; abel

/-- Homogeneity scale `260/h` Mpc for `h = 0.674`. -/
theorem homogeneity_scale : (385 : ℝ) < 260 / 0.674 ∧ 260 / 0.674 < (386 : ℝ) := by
  constructor <;> norm_num

/-- Solar velocity relative to the CMB (km/s), Planck 2018. -/
axiom v_sun : ℝ
axiom v_sun_bar : (pm 369.82 0.11).mem v_sun

/-- Measured dipole amplitude (mK), Planck 2018. -/
axiom dipole_measured : ℝ
axiom dipole_bar : (pm 3.36208 0.00099).mem dipole_measured

/-- Kinematic prediction (mK): `T₀ v / c`, with `c` in km/s. -/
noncomputable def dipole_theory : ℝ := 2725.48 * v_sun / 299792.458

/-- The central values agree: `2725.48 · 369.82 / 299792.458 ≈ 3.36212` mK lies inside the
measured bar. -/
theorem dipole_central : (pm 3.36208 0.00099).mem (2725.48 * 369.82 / 299792.458) := by
  constructor <;> norm_num [pm]

/-- With both error bars, prediction and measurement differ by less than the sum of the two
uncertainties (≈ 0.0010 + 0.00099 mK, rounded up to 0.0021): the dipole is consistent with being
purely kinematic. -/
theorem dipole_consistent : |dipole_theory - dipole_measured| < 0.0021 := by
  obtain ⟨h1, h2⟩ := v_sun_bar
  obtain ⟨h3, h4⟩ := dipole_bar
  simp only [pm] at h1 h2 h3 h4
  unfold dipole_theory
  have ht1 : (3.3611 : ℝ) ≤ 2725.48 * v_sun / 299792.458 := by
    rw [le_div_iff₀ (by norm_num)]; norm_num at h1 ⊢; linarith
  have ht2 : 2725.48 * v_sun / 299792.458 ≤ (3.36312 : ℝ) := by
    rw [div_le_iff₀ (by norm_num)]; norm_num at h2 ⊢; linarith
  rw [abs_lt]
  norm_num at h3 h4
  constructor <;> linarith

end WikiPhysics.CosmologicalPrinciple
