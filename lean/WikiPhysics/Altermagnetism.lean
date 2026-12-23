import WikiPhysics.Basic

/-!
# Altermagnetism — a d-wave spin-split band model and zero net magnetisation

* Experimental axiom: Bohr magneton, CODATA 2018, μ_B = 9.274 010 0783(28)·10⁻²⁴ J T⁻¹.
* Propagated bar: if the Mn²⁺ moments (5 μ_B each) in MnTe (2 Mn per hexagonal cell of
  volume ≈ 100.0 Å³) were all parallel, the magnetisation would be n·5μ_B ∈ [9.2740, 9.2741]·10⁵ A/m.
  In the altermagnet the two sublattices cancel and the net value is zero; the number only shows
  what is being cancelled. Propagation of the axiom's bar, not a test of altermagnetism.
* Theory (algebra) for E_s(kx, ky) = t(kx² + ky²) + s J (kx² − ky²), s = ±1:
  inversion E_s(−k) = E_s(k); a 90° rotation exchanges the spins, E_s(ky, −kx) = E_{−s}(kx, ky);
  the splitting vanishes on the nodal lines kx = ±ky; the splitting summed over a k-point and its
  90°-rotated partner is zero (no net magnetisation from a C₄-symmetric Fermi sea).
-/

namespace WikiPhysics.Altermagnetism

def codataMuB : Bar := ⟨9.2740100783e-24 - 0.0000000028e-24, 9.2740100783e-24 + 0.0000000028e-24⟩

axiom bohrMagneton : ℝ
axiom muB_measured : codataMuB.mem bohrMagneton

theorem ferro_magnetisation (m : ℝ) (hm : codataMuB.mem m) :
    (9.2740e5 : ℝ) ≤ (2 / 100.0e-30) * 5 * m ∧ (2 / 100.0e-30) * 5 * m ≤ (9.2741e5 : ℝ) := by
  obtain ⟨h1, h2⟩ := hm
  have h1' : (9.2740100783e-24 - 0.0000000028e-24 : ℝ) ≤ m := h1
  have h2' : m ≤ (9.2740100783e-24 + 0.0000000028e-24 : ℝ) := h2
  constructor <;> nlinarith

def E (t J s kx ky : ℝ) : ℝ := t * (kx ^ 2 + ky ^ 2) + s * J * (kx ^ 2 - ky ^ 2)

theorem inversion (t J s kx ky : ℝ) : E t J s (-kx) (-ky) = E t J s kx ky := by
  unfold E; ring

theorem rotation_swaps_spin (t J s kx ky : ℝ) : E t J s ky (-kx) = E t J (-s) kx ky := by
  unfold E; ring

theorem nodal_line (t J kx : ℝ) : E t J 1 kx kx = E t J (-1) kx kx := by
  unfold E; ring

theorem splitting_cancels (J kx ky : ℝ) :
    J * (kx ^ 2 - ky ^ 2) + J * (ky ^ 2 - (-kx) ^ 2) = 0 := by ring

end WikiPhysics.Altermagnetism
