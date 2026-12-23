import WikiPhysics.Basic

/-!
# ADM formalism — the Hamiltonian constraint as the Friedmann equation, ADM mass

* Experimental axiom: Planck 2018 (TT,TE,EE+lowE+lensing), H₀ = 67.4 ± 0.5 km s⁻¹ Mpc⁻¹.
* Theory (algebra): for the slicing N = 1, Nⁱ = 0, γᵢⱼ = a²δᵢⱼ of a flat FLRW universe,
  Kᵢⱼ = −a ȧ δᵢⱼ, K = −3H, KᵢⱼKⁱʲ = 3H², and the Hamiltonian constraint
  ³R + K² − KᵢⱼKⁱʲ = 16πGρ becomes 6H² = 16πGρ, i.e. the Friedmann equation H² = 8πGρ/3.
* Propagated bar: the critical density ρ_c = 3H₀²/(8πG) lies in [8.40, 8.67]·10⁻²⁷ kg m⁻³ for every
  H₀ in the Planck bar (G = 6.6743·10⁻¹¹, CODATA 2018 central value; 1 Mpc = 3.0857·10²² m).
  This propagates the axiom's bar; it is not an independent test.
* Excluded: the SH0ES distance-ladder value 73.04 km s⁻¹ Mpc⁻¹ lies outside the Planck bar
  (the "Hubble tension"); this is a statement about two measurements, not about ADM.
* ADM mass: for γᵢⱼ = ψ⁴δᵢⱼ with ψ = 1 + M/2r, the leading flux integrand 4M/r² over a sphere of area
  4πr², divided by 16π, gives exactly M. The isotropic lapse (1 − M/2r)/(1 + M/2r) vanishes at r = M/2.
-/

namespace WikiPhysics.ADMFormalism

def planckH0 : Bar := ⟨67.4 - 0.5, 67.4 + 0.5⟩

axiom hubbleConstant : ℝ
axiom planck_measured : planckH0.mem hubbleConstant

/-- K² − KᵢⱼKⁱʲ for K = −3H and KᵢⱼKⁱʲ = 3H². -/
theorem constraint_flrw (H : ℝ) : (-3 * H) ^ 2 - 3 * H ^ 2 = 6 * H ^ 2 := by ring

/-- 6H² = 16πGρ is the Friedmann equation H² = 8πGρ/3. -/
theorem friedmann (H G ρ : ℝ) : 6 * H ^ 2 = 16 * Real.pi * G * ρ ↔
    H ^ 2 = 8 * Real.pi * G * ρ / 3 := by
  constructor <;> intro h <;> linarith

theorem critical_density (x : ℝ) (hx : planckH0.mem x) :
    (8.40e-27 : ℝ) * (8 * Real.pi * 6.6743e-11) ≤ 3 * (x * 1e3 / 3.0857e22) ^ 2 ∧
    3 * (x * 1e3 / 3.0857e22) ^ 2 ≤ (8.67e-27 : ℝ) * (8 * Real.pi * 6.6743e-11) := by
  obtain ⟨h1, h2⟩ := hx
  have h1' : (67.4 - 0.5 : ℝ) ≤ x := h1
  have h2' : x ≤ (67.4 + 0.5 : ℝ) := h2
  have e : (3 : ℝ) * (x * 1e3 / 3.0857e22) ^ 2 = 3e6 / 3.0857e22 ^ 2 * x ^ 2 := by ring
  have lo : (66.9 : ℝ) ^ 2 ≤ x ^ 2 := by nlinarith
  have hi : x ^ 2 ≤ (67.9 : ℝ) ^ 2 := by nlinarith
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  rw [e]
  constructor <;> nlinarith

theorem shoes_excluded : ¬ planckH0.mem 73.04 := by
  rintro ⟨_, h⟩
  have h' : (73.04 : ℝ) ≤ 67.4 + 0.5 := h
  norm_num at h'

theorem adm_mass_schwarzschild (M r : ℝ) (hr : r ≠ 0) :
    (4 * M / r ^ 2) * (4 * Real.pi * r ^ 2) / (16 * Real.pi) = M := by
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

theorem lapse_zero_at_throat (M : ℝ) (hM : M ≠ 0) :
    (1 - M / (2 * (M / 2))) / (1 + M / (2 * (M / 2))) = 0 := by
  have : M / (2 * (M / 2)) = 1 := by field_simp
  rw [this]; norm_num

end WikiPhysics.ADMFormalism
