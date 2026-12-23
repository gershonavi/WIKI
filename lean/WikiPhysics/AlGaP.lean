import WikiPhysics.Basic

/-!
# Aluminium gallium phosphide — Vegard's law, lattice mismatch to silicon, photon wavelengths

* Experimental axiom: lattice parameter of silicon, CODATA 2018,
  a(Si) = 5.431 020 511(89) Å (at 22.5 °C, in vacuum).
* Propagated bar: the mismatch of GaP (a = 5.4505 Å) to silicon, (a − a_Si)/a_Si, lies in
  [0.3586, 0.3587] %; of AlP (5.4635 Å) in [0.5980, 0.5981] %. Propagation of the axiom's bar;
  the GaP and AlP lattice constants are taken as given round values.
* Theory (algebra): Vegard's law a(x) = x a_AlP + (1 − x) a_GaP is linear, so a(1/2) is the mean;
  with a gap that interpolates linearly between 2.26 and 2.45 eV, the photon wavelength
  λ = hc/E (hc = 1239.84198 eV nm, exact) runs from ≈ 548.6 nm (GaP) to ≈ 506.1 nm (AlP).
-/

namespace WikiPhysics.AlGaP

def codataSi : Bar := ⟨5.431020511 - 0.000000089, 5.431020511 + 0.000000089⟩

axiom aSi : ℝ
axiom aSi_measured : codataSi.mem aSi

theorem gap_mismatch (a : ℝ) (ha : codataSi.mem a) :
    (0.003586 : ℝ) ≤ (5.4505 - a) / a ∧ (5.4505 - a) / a ≤ (0.003587 : ℝ) := by
  obtain ⟨h1, h2⟩ := ha
  have h1' : (5.431020511 - 0.000000089 : ℝ) ≤ a := h1
  have h2' : a ≤ (5.431020511 + 0.000000089 : ℝ) := h2
  have hpos : (0 : ℝ) < a := by linarith
  constructor
  · rw [le_div_iff₀ hpos]; linarith
  · rw [div_le_iff₀ hpos]; linarith

theorem alp_mismatch (a : ℝ) (ha : codataSi.mem a) :
    (0.005980 : ℝ) ≤ (5.4635 - a) / a ∧ (5.4635 - a) / a ≤ (0.005981 : ℝ) := by
  obtain ⟨h1, h2⟩ := ha
  have h1' : (5.431020511 - 0.000000089 : ℝ) ≤ a := h1
  have h2' : a ≤ (5.431020511 + 0.000000089 : ℝ) := h2
  have hpos : (0 : ℝ) < a := by linarith
  constructor
  · rw [le_div_iff₀ hpos]; linarith
  · rw [div_le_iff₀ hpos]; linarith

theorem vegard_midpoint (aA aG : ℝ) : (1 / 2) * aA + (1 - 1 / 2) * aG = (aA + aG) / 2 := by ring

theorem wavelengths :
    (548.6 : ℝ) ≤ 1239.84198 / 2.26 ∧ (1239.84198 / 2.26 : ℝ) ≤ 548.7 ∧
    (506.0 : ℝ) ≤ 1239.84198 / 2.45 ∧ (1239.84198 / 2.45 : ℝ) ≤ 506.1 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

end WikiPhysics.AlGaP
