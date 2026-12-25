import WikiPhysics.Basic

/-!
# Charge (physics) (מטען (פיזיקה))

**Experimental axiom**: the neutrality of matter, `|q_p + q_e|`, measured by Bressi et al.
(Phys. Rev. A 83, 052101 (2011)) as `(−0.1 ± 1.1) × 10⁻²¹ e`; the bar `[−1.2, 1.0] × 10⁻²¹ e`
is the published one. Theory: with the Standard Model charge assignments
`Q = T₃ + Y_W/2`, the proton `uud` has `2/3 + 2/3 − 1/3 = 1` and the electron `−1`, so
`q_p + q_e = 0`, which lies in the bar (`neutrality_within_error_bar`).

Exact checks:
* Noether current of a complex Klein–Gordon field: if `□φ = −m²φ` and `□φ* = −m²φ*`, the
  divergence `i(φ* □φ − φ □φ*)` vanishes;
* Gell-Mann–Nishijima `Q = I₃ + Y/2` for `u, d, s` quarks and for the proton and neutron;
* the electric charges of one generation (with colour multiplicity 3) add to zero;
* dimension sum rules `2 ⊗ 2 = 3 ⊕ 1`, `3 ⊗ 3̄ = 8 ⊕ 1`, `3 ⊗ 3 = 6 ⊕ 3̄`.
-/

namespace WikiPhysics.ChargePhysics

open WikiPhysics

theorem noether_current (φ φs boxφ boxφs m : ℂ) (h1 : boxφ = -m ^ 2 * φ) (h2 : boxφs = -m ^ 2 * φs) :
    Complex.I * (φs * boxφ - φ * boxφs) = 0 := by
  rw [h1, h2]; ring

def gmn (I3 Y : ℚ) : ℚ := I3 + Y / 2

theorem quark_charges : gmn (1/2) (1/3) = 2/3 ∧ gmn (-1/2) (1/3) = -1/3 ∧ gmn 0 (-2/3) = -1/3 := by
  unfold gmn; norm_num

theorem nucleons : gmn (1/2) 1 = 1 ∧ gmn (-1/2) 1 = 0 := by unfold gmn; norm_num

theorem generation_sum :
    3 * (gmn (1/2) (1/3) + gmn (-1/2) (1/3)) + (gmn (1/2) (-1) + gmn (-1/2) (-1)) = 0 := by
  unfold gmn; norm_num

theorem dims : 2 * 2 = 3 + 1 ∧ 3 * 3 = 8 + 1 ∧ 3 * 3 = 6 + 3 := by norm_num

/-- Theory: `q_p + q_e` in units of e. -/
noncomputable def neutrality_theory : ℝ := (2/3 + 2/3 - 1/3) + (-1)

axiom neutrality_measured : ℝ
def neutrality_bar : Bar := ⟨-1.2e-21, 1.0e-21⟩
axiom neutrality_measured_bar : neutrality_bar.mem neutrality_measured

theorem neutrality_within_error_bar : neutrality_bar.mem neutrality_theory := by
  simp only [neutrality_bar, Bar.mem, neutrality_theory]; norm_num

end WikiPhysics.ChargePhysics
