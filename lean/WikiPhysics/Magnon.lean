import WikiPhysics.Basic

/-!
# Magnon — מגנון

Checks of the derivations and worked numbers in the article. Energies of the Heisenberg chain are in
units of J·S (H = −J Σ S_i·S_j, each bond once).

* `plane_wave_eigen`: the hopping identity behind the one-magnon dispersion,
  2 cos x − cos(x+θ) − cos(x−θ) = 2(1 − cos θ) cos x, i.e. a plane wave is an eigenvector of the
  one-flip Hamiltonian with excitation energy ε(θ) = 2JS(1 − cos ka).
* `ring4_energies`: for a ring of N = 4 spins the allowed ka = 0, π/2, π, 3π/2 give ε = 0, 2, 4, 2,
  whose sum 8 = 2N is the trace of the one-flip hopping matrix.
* `eps_le_quadratic`, `eps_nonneg`: 0 ≤ 2(1 − cos θ) ≤ θ², so the quadratic law D k² (D = JSa²) is the
  small-k limit and an upper bound.
* `afm_dispersion`: √(1 − cos²θ) = |sin θ|, so zJS√(1 − γ_k²) is 2JS|sin ka| on a chain.
* `bogoliubov_freq`: if ħω satisfies (A − ħω)(−A − ħω) + B² = 0 then (ħω)² = A² − B².
* `bloch_iron`: with k_B T at 300 K from the exact SI constants, D = 280 meV·Å², ζ(3/2) ≈ 2.612,
  the bcc lattice constant 2.8665 Å and 2.22 μ_B per atom, the Bloch-law magnetization drop
  2 ζ(3/2) x^{3/2} / (n μ) with x = k_B T/(4πD) lies between 1.7 % and 1.8 %.
* `zeeman_gap`: g μ_B B/h = g e B/(4π m_e) for g = 2.0023 and B = 1 T lies between 28.0 and 28.05 GHz.
* `stokes_ratio_2K`: ħω/(k_B T) for a 10 GHz magnon at 2 K is between 0.2399 and 0.2400.

No experimental axiom: D = 280 meV·Å² for iron is a rounded literature value used as an input to an
estimate, not compared with a measurement inside this file; ζ(3/2) and the electron mass are
written as definitions with their quoted digits.
-/

namespace WikiPhysics.Magnon

noncomputable section

open Real

/-- One-magnon excitation energy of a chain, in units of J·S. -/
def eps (θ : ℝ) : ℝ := 2 * (1 - Real.cos θ)

theorem plane_wave_eigen (θ x : ℝ) :
    2 * Real.cos x - Real.cos (x + θ) - Real.cos (x - θ) = eps θ * Real.cos x := by
  unfold eps
  rw [Real.cos_add, Real.cos_sub]
  ring

theorem ring4_energies :
    eps 0 = 0 ∧ eps (π / 2) = 2 ∧ eps π = 4 ∧ eps (3 * π / 2) = 2 ∧
      eps 0 + eps (π / 2) + eps π + eps (3 * π / 2) = 2 * 4 := by
  have h3 : Real.cos (3 * π / 2) = 0 := by
    have : 3 * π / 2 = π / 2 + π := by ring
    rw [this, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
  unfold eps
  rw [Real.cos_zero, Real.cos_pi_div_two, Real.cos_pi, h3]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem eps_le_quadratic (θ : ℝ) : eps θ ≤ θ ^ 2 := by
  unfold eps
  have := Real.one_sub_sq_div_two_le_cos (x := θ)
  linarith

theorem eps_nonneg (θ : ℝ) : 0 ≤ eps θ := by
  unfold eps
  have := Real.cos_le_one θ
  linarith

theorem afm_dispersion (θ : ℝ) : Real.sqrt (1 - Real.cos θ ^ 2) = |Real.sin θ| := by
  rw [← Real.sin_sq, Real.sqrt_sq_eq_abs]

theorem bogoliubov_freq (A B w : ℝ) (h : (A - w) * (-A - w) + B ^ 2 = 0) :
    w ^ 2 = A ^ 2 - B ^ 2 := by
  nlinarith [h]

/-- k_B T at 300 K in meV. -/
def kT300 : ℝ := 300 * kB / e * 1000
/-- Spin-wave stiffness of iron (rounded), meV·Å². -/
def D_Fe : ℝ := 280
def zeta32 : ℝ := 2.612
def xFe : ℝ := kT300 / (4 * π * D_Fe)
/-- Magnon density, Å⁻³. -/
def nMag : ℝ := zeta32 * xFe * Real.sqrt xFe
/-- Atoms per Å³ in bcc iron. -/
def rhoFe : ℝ := 2 / 2.8665 ^ 3
def dropFe : ℝ := 2 * nMag / (rhoFe * 2.22)

theorem kT300_val : (25.851 : ℝ) < kT300 ∧ kT300 < 25.853 := by
  unfold kT300 kB e
  constructor <;> norm_num

theorem xFe_bounds : (7.345e-3 : ℝ) < xFe ∧ xFe < (7.350e-3 : ℝ) := by
  obtain ⟨k1, k2⟩ := kT300_val
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hd : (0 : ℝ) < 4 * π * D_Fe := by unfold D_Fe; positivity
  unfold xFe
  constructor
  · rw [lt_div_iff₀ hd]; unfold D_Fe; nlinarith
  · rw [div_lt_iff₀ hd]; unfold D_Fe; nlinarith

theorem sqrt_xFe_bounds : (0.0857 : ℝ) < Real.sqrt xFe ∧ Real.sqrt xFe < (0.08574 : ℝ) := by
  obtain ⟨x1, x2⟩ := xFe_bounds
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; nlinarith
  · rw [Real.sqrt_lt' (by norm_num)]; nlinarith

theorem bloch_iron : (0.017 : ℝ) < dropFe ∧ dropFe < (0.018 : ℝ) := by
  obtain ⟨x1, x2⟩ := xFe_bounds
  obtain ⟨s1, s2⟩ := sqrt_xFe_bounds
  have hn1 : (1.6440e-3 : ℝ) < nMag := by
    unfold nMag zeta32
    have : (7.345e-3 : ℝ) * 0.0857 < xFe * Real.sqrt xFe := by nlinarith
    nlinarith
  have hn2 : nMag < (1.6461e-3 : ℝ) := by
    unfold nMag zeta32
    have : xFe * Real.sqrt xFe < (7.350e-3 : ℝ) * 0.08574 := by nlinarith
    nlinarith
  have hr1 : (0.18850 : ℝ) < rhoFe * 2.22 := by unfold rhoFe; norm_num
  have hr2 : rhoFe * 2.22 < (0.18851 : ℝ) := by unfold rhoFe; norm_num
  have hr0 : (0 : ℝ) < rhoFe * 2.22 := by linarith
  unfold dropFe
  constructor
  · rw [lt_div_iff₀ hr0]; nlinarith
  · rw [div_lt_iff₀ hr0]; nlinarith

/-- Electron mass (CODATA 2018 digits), kg. -/
def m_e : ℝ := 9.1093837015e-31

theorem zeeman_gap :
    (28.0e9 : ℝ) < 2.0023 * e * 1 / (4 * π * m_e) ∧ 2.0023 * e * 1 / (4 * π * m_e) < (28.05e9 : ℝ) := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hd : (0 : ℝ) < 4 * π * m_e := by unfold m_e; positivity
  constructor
  · rw [lt_div_iff₀ hd]; unfold m_e e; nlinarith
  · rw [div_lt_iff₀ hd]; unfold m_e e; nlinarith

theorem stokes_ratio_2K :
    (0.2399 : ℝ) < h * 10e9 / (kB * 2) ∧ h * 10e9 / (kB * 2) < (0.2400 : ℝ) := by
  unfold h kB
  constructor <;> norm_num

end

end WikiPhysics.Magnon
