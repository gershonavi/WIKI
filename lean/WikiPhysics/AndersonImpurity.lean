import WikiPhysics.Basic

/-!
# Anderson impurity model — atomic limit, Friedel sum rule, Schrieffer–Wolff, and a measured Kondo scale

* Experimental axiom: Kondo temperature of a single Co adatom on Cu(111) from the width of the
  STM Fano resonance (Knorr et al., Phys. Rev. Lett. 88, 096804, 2002): T_K = 54 ± 2 K.
* Propagated bar: k_B T_K (k_B exact SI) lies in [4.48, 4.83] meV.
* Exclusion: a bare d-level width of 0.1 eV (≈ 1160 K) is outside the bar: the observed resonance
  is a many-body (Kondo) resonance at least twenty times narrower than the hybridisation width.
  This is an order-of-magnitude statement about which scale is observed; the measurement fixes
  T_K, it does not test the Anderson parameters, which are not measured independently.
* Theory (algebra): local-moment window of the atomic limit; particle–hole symmetric occupation
  n = 1/2 from the Friedel sum rule; the Schrieffer–Wolff coupling J = 8V²/U at the symmetric
  point; the Hartree–Fock moment criterion U > πΔ for an example.
-/

namespace WikiPhysics.AndersonImpurity

def knorr2002 : Bar := ⟨54 - 2, 54 + 2⟩

axiom kondoT : ℝ
axiom kondoT_measured : knorr2002.mem kondoT

def kB_eV : ℝ := 8.617333262e-5

theorem kondo_energy (T : ℝ) (hT : knorr2002.mem T) :
    (4.48e-3 : ℝ) ≤ kB_eV * T ∧ kB_eV * T ≤ (4.83e-3 : ℝ) := by
  obtain ⟨h1, h2⟩ := hT
  have h1' : (54 - 2 : ℝ) ≤ T := h1
  have h2' : T ≤ (54 + 2 : ℝ) := h2
  unfold kB_eV
  constructor <;> nlinarith

theorem bare_width_excluded : ¬ knorr2002.mem (0.1 / 8.617333262e-5) := by
  rintro ⟨_, h⟩
  have h' : (0.1 / 8.617333262e-5 : ℝ) ≤ 54 + 2 := h
  rw [div_le_iff₀ (by norm_num)] at h'
  norm_num at h'

/-- Atomic limit: with ε_d < 0 < ε_d + U, the singly occupied level lies below both the empty
(energy 0) and the doubly occupied (2ε_d + U) states. -/
theorem local_moment_window (ed U : ℝ) (h1 : ed < 0) (h2 : 0 < ed + U) :
    ed < 0 ∧ ed < 2 * ed + U := by
  constructor <;> linarith

/-- Friedel sum rule at the particle–hole symmetric point: n_σ = 1/2 − arctan(0)/π = 1/2. -/
theorem friedel_symmetric : (1/2 : ℝ) - Real.arctan 0 / Real.pi = 1/2 := by
  simp

/-- Schrieffer–Wolff at ε_d = −U/2: 2V² (1/|ε_d| + 1/(ε_d+U)) = 8V²/U. -/
theorem schrieffer_wolff_symmetric (V U : ℝ) (hU : U ≠ 0) :
    2 * V^2 * (1 / (U/2) + 1 / (-U/2 + U)) = 8 * V^2 / U := by
  have : -U/2 + U = U/2 := by ring
  rw [this]; field_simp; ring

/-- Hartree–Fock criterion example: U = 1 eV, Δ = 0.1 eV gives U/(πΔ) > 3 > 1. -/
theorem hf_moment_example : (3 : ℝ) < 1 / (Real.pi * 0.1) := by
  have := Real.pi_lt_d2
  rw [lt_div_iff₀ (by positivity)]
  nlinarith

end WikiPhysics.AndersonImpurity
