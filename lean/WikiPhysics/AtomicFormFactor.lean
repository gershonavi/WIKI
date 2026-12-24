import WikiPhysics.Basic

/-!
# Atomic form factor — the curvature at Q = 0 and the diamagnetism of helium

The small-Q expansion of the X-ray form factor is f(Q) = Z − Q² Σ⟨r²⟩/6 + …, so the
curvature at Q = 0 measures the same Σ⟨r²⟩ that sets the Langevin diamagnetic susceptibility
χ_m = −μ₀ N_A e² Σ⟨r²⟩ / (6 mₑ).

* Constants taken as given (CODATA 2018): μ₀/4π = 1.00000000055 × 10⁻⁷, N_A, e, mₑ, a₀.
* Experimental axiom: molar susceptibility of helium gas, −1.88 × 10⁻⁶ cm³/mol (CGS),
  with *our* bar ± 0.04 × 10⁻⁶ (literature values scatter by about this much).
* Theory: Σ⟨r²⟩ = 2.387 a₀² from the Hartree–Fock wavefunction (taken as given).
  - `hf_within`: χ_m ∈ bar;
  - `zeff_excluded`: one-parameter screened hydrogenic orbitals (Z_eff = 27/16, Σ⟨r²⟩ = 2.107 a₀²)
    are excluded;
  - `unscreened_excluded`: unscreened Z = 2 orbitals (Σ⟨r²⟩ = 1.5 a₀²) are excluded.
-/

namespace WikiPhysics.AtomicFormFactor

def mu0over4pi : ℝ := 1.00000000055e-7
def NA : ℝ := 6.02214076e23
def eC : ℝ := 1.602176634e-19
def me : ℝ := 9.1093837015e-31
def a0 : ℝ := 5.29177210903e-11

/-- Molar susceptibility in CGS units (cm³/mol) for Σ⟨r²⟩ = s · a₀². -/
noncomputable def chiCGS (s : ℝ) : ℝ := -(mu0over4pi * 1e6) * NA * eC ^ 2 * (s * a0 ^ 2) / (6 * me)

def chiBar : Bar := ⟨-1.88e-6 - 0.04e-6, -1.88e-6 + 0.04e-6⟩
axiom chiHe : ℝ
axiom chiHe_measured : chiBar.mem chiHe

theorem hf_within : chiBar.mem (chiCGS 2.387) := by
  unfold chiBar chiCGS mu0over4pi NA eC me a0
  constructor <;> norm_num

theorem zeff_excluded : ¬ chiBar.mem (chiCGS 2.107) := by
  unfold chiBar chiCGS mu0over4pi NA eC me a0
  rintro ⟨-, h⟩; norm_num at h

theorem unscreened_excluded : ¬ chiBar.mem (chiCGS 1.5) := by
  unfold chiBar chiCGS mu0over4pi NA eC me a0
  rintro ⟨-, h⟩; norm_num at h

end WikiPhysics.AtomicFormFactor
