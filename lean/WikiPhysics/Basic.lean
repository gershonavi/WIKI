import Mathlib

/-!
# Conventions for the physics articles

* **Exact constants.** Since 20 May 2019 the SI fixes seven constants exactly
  (h, e, k_B, N_A, c, Δν_Cs, K_cd). They are ordinary definitions here.
* **Experiment = axiom with an error bar.** A measured quantity is an unknown real
  number `x` (an `axiom`), together with an axiom saying that `x` lies in the
  measured interval `value ± error`. Such an axiom pair is always consistent
  (some real number lies in a non-empty interval), so it cannot make the system
  inconsistent.
* **Theory = definitions + proofs.** A theoretical prediction is a definition built
  from the constants and from other measured inputs. A theorem named
  `*_within_error_bar` proves that the prediction falls inside the measured interval:
  the theory *derives* the experimental axiom to within its error bar.
  A theorem named `*_outside_error_bar` proves the opposite (a historical measurement
  that the modern value contradicts).
* Plain arithmetic in an article (unit conversions, sums in a table) is checked
  with `norm_num`.
-/

namespace WikiPhysics

/-- A closed interval `[lo, hi]`, used as an experimental error bar. -/
structure Bar where
  lo : ℝ
  hi : ℝ

/-- `x` lies inside the error bar. -/
abbrev Bar.mem (b : Bar) (x : ℝ) : Prop := b.lo ≤ x ∧ x ≤ b.hi

/-- `value ± err`. -/
abbrev pm (value err : ℝ) : Bar := ⟨value - err, value + err⟩

/-! ## SI defining constants (exact) -/

/-- Planck constant, J s. -/
def h : ℝ := 6.62607015e-34
/-- Elementary charge, C. -/
def e : ℝ := 1.602176634e-19
/-- Boltzmann constant, J/K. -/
def kB : ℝ := 1.380649e-23
/-- Avogadro constant, 1/mol. -/
def NA : ℝ := 6.02214076e23
/-- Speed of light in vacuum, m/s. -/
def c : ℝ := 299792458

/-- Molar gas constant R = k_B N_A (exact). -/
def R : ℝ := kB * NA

/-! ## Measured constants (CODATA 2022), as axioms with error bars -/

/-- Electron mass, kg. -/
axiom m_e : ℝ
/-- CODATA 2022: m_e = 9.1093837139(28) × 10⁻³¹ kg, i.e. between 9.1093837111 and
9.1093837167 (× 10⁻³¹ kg). -/
axiom m_e_bar : 9.1093837111e-31 ≤ m_e ∧ m_e ≤ 9.1093837167e-31

lemma m_e_pos : 0 < m_e := by
  have := m_e_bar.1
  have h0 : (0:ℝ) < 9.1093837111e-31 := by norm_num
  linarith

end WikiPhysics
