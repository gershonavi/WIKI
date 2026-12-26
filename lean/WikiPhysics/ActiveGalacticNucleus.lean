import WikiPhysics.Basic

/-!
# Active galactic nucleus (גרעין גלקסיה פעיל)

Checks of the worked examples of the article. Inputs (ours, rounded): `1 au = 1.495978707 × 10¹¹ m`
(exact), `M☉ = 1.98847 × 10³⁰ kg`, `1 yr = 3.15576 × 10⁷ s`, Eddington luminosity per solar mass
`1.26 × 10³¹ W`.

* **Light-crossing size**: a variability time of one day limits the source to `c · 1 d`, between
  173 and 174 au.
* **Accretion rate** for `L = 10³⁹ W` and efficiency `η = 0.1`: `L/(ηc²)` between 1.76 and 1.77
  solar masses per year.
* **Eddington mass**: `10³⁹ W / 1.26 × 10³¹ W` is between `7.9 × 10⁷` and `8.0 × 10⁷` solar masses.
* **Superluminal motion**: `β_app = β sin θ/(1 − β cos θ)`; at `cos θ = β` (so `sin θ = 1/γ`,
  i.e. `sin² θ = 1 − β²`) the apparent speed is `βγ` (symbolic, in squared form).

**Experimental axiom**: the mass of Sagittarius A*, `4.3 × 10⁶ M☉`, with a bar of
`± 0.1 × 10⁶` that is *ours* (values quoted from memory). Kepler's third law in solar units,
`M = a³/T²` with the S2 orbit `a = 1031 au`, `T = 16.05 yr` (our quoted inputs, which depend
on the adopted distance to the Galactic Centre), gives about `4.25 × 10⁶ M☉`, inside the bar
(`sgrA_within_error_bar`).
-/

namespace WikiPhysics.ActiveGalacticNucleus

open WikiPhysics

theorem light_day : 173 < c * 86400 / 1.495978707e11 ∧ c * 86400 / 1.495978707e11 < 174 := by
  unfold c; constructor <;> norm_num

theorem accretion_rate : 1.76 < 1e39 / (0.1 * c ^ 2) * 3.15576e7 / 1.98847e30 ∧
    1e39 / (0.1 * c ^ 2) * 3.15576e7 / 1.98847e30 < 1.77 := by
  unfold c; constructor <;> norm_num

theorem eddington_mass : 7.9e7 < (1e39 : ℝ) / 1.26e31 ∧ (1e39 : ℝ) / 1.26e31 < 8.0e7 := by
  constructor <;> norm_num

/-- At `cos θ = β`, `sin² θ = 1 − β²`, the apparent speed squared is `β²/(1 − β²) = (βγ)²`. -/
theorem superluminal_max (β : ℝ) (h : 1 - β ^ 2 ≠ 0) :
    β ^ 2 * (1 - β ^ 2) / (1 - β * β) ^ 2 = β ^ 2 / (1 - β ^ 2) := by
  rw [show (1 - β * β) = (1 - β ^ 2) by ring]
  first | (field_simp; ring) | field_simp

theorem superluminal_example : 9.9 ^ 2 < (0.995 : ℝ) ^ 2 / (1 - 0.995 ^ 2) ∧
    (0.995 : ℝ) ^ 2 / (1 - 0.995 ^ 2) < 10 ^ 2 := by
  constructor <;> norm_num

noncomputable def keplerMass : ℝ := (1031 : ℝ) ^ 3 / 16.05 ^ 2

axiom massSgrA : ℝ
/-- `(4.3 ± 0.1) × 10⁶` solar masses (our bar). -/
axiom massSgrA_bar : (pm 4.3e6 0.1e6).mem massSgrA

theorem sgrA_within_error_bar : (pm 4.3e6 0.1e6).mem keplerMass := by
  unfold keplerMass pm Bar.mem; constructor <;> norm_num

end WikiPhysics.ActiveGalacticNucleus
