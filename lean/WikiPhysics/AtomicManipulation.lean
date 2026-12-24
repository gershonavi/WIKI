import WikiPhysics.Basic

/-!
# Atomic manipulation — the Fermi wavelength of the Cu(111) surface state

Quantum corrals and the quantum mirage are built on Cu(111), whose Shockley surface state is
a two-dimensional free-electron gas with band bottom E₀ below the Fermi level and effective
mass m*. Its Fermi wavelength is λ_F = 2π/k_F with ħ²k_F²/(2m*) = |E₀|, i.e.
λ_F² = 4π²ħ² / (2 m* mₑ |E₀|).

* Constants: ħ and mₑ (CODATA 2018), e (exact SI).
* Inputs from photoemission, taken as given: |E₀| = 0.44 eV, m* = 0.38 mₑ.
* Experimental axiom: λ_F read off the STM standing waves (period λ_F/2 ≈ 15 Å),
  λ_F = 29.5 Å with *our* bar ± 1.5 Å.
* `surface_state_within`: the photoemission parameters give λ_F inside the bar;
* `free_mass_excluded`: the same band bottom with the free-electron mass (m* = 1) is excluded.

The check ties two independent measurements (photoemission band and STM standing waves);
it does not compute the corral eigenstates or the mirage.
-/

namespace WikiPhysics.AtomicManipulation

def hbarJ : ℝ := 1.054571817e-34
def meKg : ℝ := 9.1093837015e-31

/-- 4ħ²/(2 m* mₑ |E₀|) in Å², so that λ_F² = π² · this. -/
noncomputable def cSq (mstar E0 : ℝ) : ℝ := 4 * hbarJ ^ 2 / (2 * mstar * meKg * E0 * e) * 1e20

/-- Fermi wavelength in Å. -/
noncomputable def lamF (mstar E0 : ℝ) : ℝ := Real.sqrt (Real.pi ^ 2 * cSq mstar E0)

def lamBar : Bar := ⟨28.0, 31.0⟩
axiom lamMeasured : ℝ
axiom lamMeasured_mem : lamBar.mem lamMeasured

theorem surface_state_within : lamBar.mem (lamF 0.38 0.44) := by
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  have hc : cSq 0.38 0.44 = 4 * 1.054571817e-34 ^ 2 / (2 * 0.38 * 9.1093837015e-31 * 0.44 * 1.602176634e-19) * 1e20 := by
    unfold cSq hbarJ meKg e <;> rfl
  have c1 : (91.0 : ℝ) < cSq 0.38 0.44 := by rw [hc]; norm_num
  have c2 : cSq 0.38 0.44 < (91.4 : ℝ) := by rw [hc]; norm_num
  unfold lamBar lamF
  constructor
  · apply le_of_lt
    rw [Real.lt_sqrt (by norm_num)]
    nlinarith
  · apply le_of_lt
    rw [Real.sqrt_lt' (by norm_num)]
    nlinarith

theorem free_mass_excluded : ¬ lamBar.mem (lamF 1 0.44) := by
  have p2 := Real.pi_lt_d6
  have hc : cSq 1 0.44 = 4 * 1.054571817e-34 ^ 2 / (2 * 1 * 9.1093837015e-31 * 0.44 * 1.602176634e-19) * 1e20 := by
    unfold cSq hbarJ meKg e <;> rfl
  have c2 : cSq 1 0.44 < (34.8 : ℝ) := by rw [hc]; norm_num
  have hp : 0 < Real.pi := Real.pi_pos
  have hs : lamF 1 0.44 < 28 := by
    unfold lamF
    rw [Real.sqrt_lt' (by norm_num)]
    nlinarith
  unfold lamBar
  rintro ⟨h, -⟩
  linarith

end WikiPhysics.AtomicManipulation
