import WikiPhysics.Basic

/-!
# List of SI electromagnetism units — the electric dipole moment of the water molecule

* Experimental axiom: the dipole moment of H₂O in its ground state, from the Stark effect on
  millimetre-wave rotational lines, |μ_b| = 1.8546 ± 0.0006 D (Clough, Beers, Klein & Rothman,
  J. Chem. Phys. 59, 2254 (1973)).
* Within: the independent molecular-beam electric-resonance value of Dyke & Muenter (1973),
  1.8546 ± 0.0004 D.
* Excluded: the *equilibrium* dipole moment 1.8473 D (a different quantity: the value at the
  bottom of the potential well, without vibrational averaging), and the effective dipole moment of a
  molecule in liquid water, about 3 D (enhanced by the field of the neighbours).
* Unit conversion: 1 D = 10⁻²¹/c C·m, so μ lies between 6.184 × 10⁻³⁰ and 6.189 × 10⁻³⁰ C·m.
* Partial charge: with the bond length 0.9572 Å and half-angle cosine cos(52.26°) ∈ (0.6119, 0.6121),
  μ = 2 q d cos(θ/2) gives q between 0.329 e and 0.331 e.
-/

namespace WikiPhysics.ListOfSIElectromagnetismUnits

/-- Dipole moment of H₂O in debye. -/
axiom muD : ℝ
axiom clough1973 : (pm 1.8546 0.0006).mem muD

theorem molecular_beam_within_error_bar : (pm 1.8546 0.0006).mem (1.8546 : ℝ) := by
  constructor <;> norm_num

theorem equilibrium_value_excluded : ¬ (pm 1.8546 0.0006).mem (1.8473 : ℝ) := by
  rintro ⟨h, _⟩; norm_num at h

theorem liquid_value_excluded : ¬ (pm 1.8546 0.0006).mem (3 : ℝ) := by
  rintro ⟨_, h⟩; norm_num at h

/-- Dipole moment in C·m: 1 D = 10⁻²¹ / 299792458 C·m. -/
noncomputable def muSI : ℝ := muD * (1e-21 / 299792458)

theorem si_window : (6.184e-30 : ℝ) < muSI ∧ muSI < 6.189e-30 := by
  obtain ⟨h1, h2⟩ := clough1973
  change (1.8546 : ℝ) - 0.0006 ≤ muD at h1
  change muD ≤ (1.8546 : ℝ) + 0.0006 at h2
  unfold muSI
  constructor <;> nlinarith

/-- Partial charge on each hydrogen, in units of e, for a half-angle cosine `cs`. -/
noncomputable def partialCharge (cs : ℝ) : ℝ := muSI / (2 * 0.9572e-10 * cs) / 1.602176634e-19

theorem partial_charge_window (cs : ℝ) (hc1 : 0.6119 < cs) (hc2 : cs < 0.6121) :
    0.329 < partialCharge cs ∧ partialCharge cs < 0.331 := by
  obtain ⟨s1, s2⟩ := si_window
  have hcs : 0 < cs := by linarith
  have hden : (0 : ℝ) < 2 * 0.9572e-10 * cs := by positivity
  unfold partialCharge
  constructor
  · rw [lt_div_iff₀ (by norm_num), lt_div_iff₀ hden]; nlinarith
  · rw [div_lt_iff₀ (by norm_num), div_lt_iff₀ hden]; nlinarith

end WikiPhysics.ListOfSIElectromagnetismUnits
