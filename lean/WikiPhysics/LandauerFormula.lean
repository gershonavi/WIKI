import WikiPhysics.Basic

/-!
# Landauer formula (נוסחת לנדאואר)

**Experimental axioms** (kΩ), non-local resistances of HgTe quantum wells (Roth et al., Science 325, 294, 2009):
`R_{14,23} ≈ 6.5` in the four-terminal H-bar and `R_{13,45} ≈ 8.6` in the six-terminal device. The paper gives no
numerical error; the bars ± 0.2 are **ours**.
* `hbar_within_error_bar`, `sixterm_within_error_bar`: the Landauer–Büttiker values `h/4e²` and `h/3e²` lie inside;
* `hbar_other_fractions_excluded`: the neighbouring simple fractions `h/3e²` and `h/5e²` are outside for the H-bar.

Derivations: `velocity_cancels`, `contact_split`, `series_add` (resistances of incoherent scatterers in series add),
`ohm`, and the solution of the Büttiker equations for a ring of 4 and 6 contacts with one channel in each direction
(`ring4`, `ring6_opposite`, `ring6_nonlocal`), and for one-way channels (`chiral`).

Not checked: the Fermi integral over energy, coherent interference, and the saddle-point curves of the figure.
-/

namespace WikiPhysics.LandauerFormula

open WikiPhysics

noncomputable section

/-- `h/e²` in kΩ -/
def RK : ℝ := WikiPhysics.h / WikiPhysics.e ^ 2 / 1000

axiom rH : ℝ
axiom rH_measured : (pm 6.5 0.2).mem rH
axiom rS : ℝ
axiom rS_measured : (pm 8.6 0.2).mem rS

lemma RK_val : (25.812 : ℝ) < RK ∧ RK < (25.813 : ℝ) := by
  unfold RK WikiPhysics.h WikiPhysics.e; constructor <;> norm_num

theorem hbar_within_error_bar : (pm 6.5 0.2).mem (RK / 4) := by
  obtain ⟨a, b⟩ := RK_val
  constructor
  · show (6.5 : ℝ) - 0.2 ≤ RK / 4
    linarith
  · show RK / 4 ≤ (6.5 : ℝ) + 0.2
    linarith

theorem sixterm_within_error_bar : (pm 8.6 0.2).mem (RK / 3) := by
  obtain ⟨a, b⟩ := RK_val
  constructor
  · show (8.6 : ℝ) - 0.2 ≤ RK / 3
    linarith
  · show RK / 3 ≤ (8.6 : ℝ) + 0.2
    linarith

theorem hbar_other_fractions_excluded : rH < RK / 3 ∧ RK / 5 < rH := by
  obtain ⟨a, b⟩ := RK_val
  have h1 : (6.5 : ℝ) - 0.2 ≤ rH := rH_measured.1
  have h2 : rH ≤ (6.5 : ℝ) + 0.2 := rH_measured.2
  constructor <;> linarith

theorem velocity_cancels (h' v : ℝ) (hv : v ≠ 0) (hh : h' ≠ 0) : 1 / (h' * v) * v = 1 / h' := by
  field_simp

theorem contact_split (T : ℝ) (hT : T ≠ 0) : 1 / T = 1 + (1 - T) / T := by
  field_simp
  ring

/-- transmission of two incoherent scatterers in series -/
def Tser (a b : ℝ) : ℝ := a * b / (1 - (1 - a) * (1 - b))

theorem series_add (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (ha1 : a ≤ 1) :
    (1 - Tser a b) / Tser a b = (1 - a) / a + (1 - b) / b := by
  have hd : 0 < 1 - (1 - a) * (1 - b) := by
    nlinarith [mul_nonneg hb.le (sub_nonneg.2 ha1)]
  have hd' := hd.ne'
  have ha' := ha.ne'
  have hb' := hb.ne'
  have key : 1 / Tser a b = (1 - (1 - a) * (1 - b)) / (a * b) := by
    unfold Tser
    rw [one_div_div]
  have hT : Tser a b ≠ 0 := by
    unfold Tser
    exact div_ne_zero (mul_ne_zero ha' hb') hd'
  have e1 : (1 - Tser a b) / Tser a b = 1 / Tser a b - 1 := by
    rw [sub_div, div_self hT]
  rw [e1, key]
  field_simp
  ring

theorem two_halves : Tser (1 / 2) (1 / 2) = 1 / 3 := by unfold Tser; norm_num

theorem ohm (lam L : ℝ) (h1 : 0 < lam) (h2 : 0 ≤ L) : 1 / (lam / (lam + L)) = 1 + L / lam := by
  have : lam + L ≠ 0 := by positivity
  have h3 := h1.ne'
  rw [one_div_div]
  field_simp

/-- ring of four contacts, current in at 1 and out at 4; resistances in units `h/e²` -/
theorem ring4 (V1 V2 V3 V4 I : ℝ) (h1 : 2 * V1 - V2 - V4 = I) (h2 : 2 * V2 - V1 - V3 = 0)
    (h3 : 2 * V3 - V2 - V4 = 0) : V2 - V3 = I / 4 := by linarith

theorem ring6_opposite (V1 V2 V3 V4 V5 V6 I : ℝ) (h1 : 2 * V1 - V2 - V6 = I) (h2 : 2 * V2 - V1 - V3 = 0)
    (h3 : 2 * V3 - V2 - V4 = 0) (h5 : 2 * V5 - V4 - V6 = 0) (h6 : 2 * V6 - V5 - V1 = 0) :
    V2 - V3 = I / 2 ∧ V1 - V4 = 3 / 2 * I := by constructor <;> linarith

/-- current from 1 to 3, voltage between 5 and 4 -/
theorem ring6_nonlocal (V1 V2 V3 V4 V5 V6 I : ℝ) (h1 : 2 * V1 - V2 - V6 = I) (h2 : 2 * V2 - V1 - V3 = 0)
    (h4 : 2 * V4 - V3 - V5 = 0) (h5 : 2 * V5 - V4 - V6 = 0) (h6 : 2 * V6 - V5 - V1 = 0) :
    V5 - V4 = I / 3 := by linarith

/-- one-way edge: a voltage probe floats to the potential of the contact before it -/
theorem chiral (V1 V2 V3 : ℝ) (h2 : V2 - V1 = 0) (h3 : V3 - V2 = 0) : V3 = V1 := by linarith

theorem numbers : (77.48 : ℝ) < 2 / RK * 1000 ∧ 2 / RK * 1000 < (77.49 : ℝ) ∧
    (129 : ℝ) < RK / 2 * (1 + 9) ∧ RK / 2 * (1 + 9) < (129.1 : ℝ) := by
  obtain ⟨a, b⟩ := RK_val
  have hp : 0 < RK := by linarith
  refine ⟨?_, ?_, by linarith, by linarith⟩
  · rw [div_mul_eq_mul_div, lt_div_iff₀ hp]; linarith
  · rw [div_mul_eq_mul_div, div_lt_iff₀ hp]; linarith

/-- electrons per second at 1 mV through one channel with T = 1/2 -/
theorem electrons_per_second : (2.41e11 : ℝ) < 77.48e-6 * 0.5 * 1e-3 / 1.602176634e-19 ∧
    77.48e-6 * 0.5 * 1e-3 / 1.602176634e-19 < (2.42e11 : ℝ) := by constructor <;> norm_num

end

end WikiPhysics.LandauerFormula
