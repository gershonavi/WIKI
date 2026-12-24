import WikiPhysics.Basic

/-!
# Thermomechanical (fountain) effect in helium II

* Axiom (order-of-magnitude handbook value; the bar is ours): specific entropy of liquid
  helium II near 1.6 K, s = (300 ± 50) J kg⁻¹ K⁻¹.
* Theory (H. London 1939): across a superleak only the entropy-free superfluid flows, and
  equilibrium of the chemical potential gives ΔP = ρ s ΔT. A column of height h balances it when
  ρ g h = ρ s ΔT, so h = s ΔT / g, independent of the density (proved below).
* Propagated: for ΔT = 10 mK, h ∈ [0.25, 0.36] m — consistent with fountains "up to 30 cm".
  Propagation of our bar only (s depends strongly on T).
-/

namespace WikiPhysics.FountainEffect

def entropyHeII : Bar := ⟨300 - 50, 300 + 50⟩

axiom s : ℝ
axiom s_measured : entropyHeII.mem s

theorem height_independent_of_density (ρ s ΔT g : ℝ) (hρ : ρ ≠ 0) (hg : g ≠ 0) :
    (ρ * s * ΔT) / (ρ * g) = s * ΔT / g := by
  field_simp <;> ring

theorem height_within (x : ℝ) (hx : entropyHeII.mem x) :
    (0.25 : ℝ) ≤ x * 0.01 / 9.81 ∧ x * 0.01 / 9.81 ≤ 0.36 := by
  obtain ⟨h1, h2⟩ := hx
  have h1' : (300 - 50 : ℝ) ≤ x := h1
  have h2' : x ≤ (300 + 50 : ℝ) := h2
  constructor
  · rw [le_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_le_iff₀ (by norm_num)]; nlinarith

theorem thirty_cm_consistent : (0.25 : ℝ) ≤ 0.30 ∧ (0.30 : ℝ) ≤ 0.36 := by norm_num

end WikiPhysics.FountainEffect
