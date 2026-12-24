import WikiPhysics.Basic

/-!
# Wearless friction (selective transfer) — Archard's wear law in a worked example

* Axiom (handbook value; the bar is ours): Vickers hardness of a tin bronze bushing,
  H = (1.00 ± 0.05) GPa.
* Theory: Archard's law V = K F s / H. Worked example: F = 1000 N, K = 10⁻⁷, sliding distance
  s = 1.4137 × 10⁷ m (50 mm shaft, 1500 rpm, 1000 h, taken as exact).
  Propagated: V ∈ [1.34, 1.49] × 10⁻⁶ m³ — propagation of our bar only; K itself is an
  illustrative value, not a measurement.
* Consistency: for any K > 0 the wear volume is positive — "wearless" means very small wear,
  not zero wear (a weak, purely logical check).
* Algebra: wear depth = V / A is linear in the running time.
-/

namespace WikiPhysics.WearlessFriction

def bronzeHardness : Bar := ⟨1.00e9 - 0.05e9, 1.00e9 + 0.05e9⟩

axiom H : ℝ
axiom H_measured : bronzeHardness.mem H

noncomputable def wearVolume (K F s h : ℝ) : ℝ := K * F * s / h

theorem volume_within (h : ℝ) (hh : bronzeHardness.mem h) :
    (1.34e-6 : ℝ) ≤ wearVolume 1e-7 1000 1.4137e7 h ∧ wearVolume 1e-7 1000 1.4137e7 h ≤ (1.49e-6 : ℝ) := by
  obtain ⟨h1, h2⟩ := hh
  have h1' : (1.00e9 - 0.05e9 : ℝ) ≤ h := h1
  have h2' : h ≤ (1.00e9 + 0.05e9 : ℝ) := h2
  have hpos : (0 : ℝ) < h := by linarith
  unfold wearVolume
  constructor
  · rw [le_div_iff₀ hpos]; nlinarith
  · rw [div_le_iff₀ hpos]; nlinarith

theorem wear_positive (K F s h : ℝ) (hK : 0 < K) (hF : 0 < F) (hs : 0 < s) (hh : 0 < h) :
    0 < wearVolume K F s h := by
  unfold wearVolume; positivity

theorem depth_linear (K F v t h A : ℝ) :
    wearVolume K F (v * t) h / A = t * (wearVolume K F v h / A) := by
  unfold wearVolume; ring

end WikiPhysics.WearlessFriction
