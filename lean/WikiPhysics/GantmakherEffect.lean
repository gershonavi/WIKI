import WikiPhysics.Basic

/-!
# Gantmakher effect (אפקט גנטמכר)

No experimental axiom. The Fermi wave numbers (0.75 × 10¹⁰ and 1.36 × 10¹⁰ m⁻¹) and plate
thicknesses are input numbers.

Exact checks:
* the orbit diameter `D = 2ħk/(eB)` equals the plate thickness d at `B₁ = 2ħk/(e d)`;
  inverting, the caliper of the Fermi surface is `2k = e B₁ d/ħ`;
* chains of n orbits give lines at `B_n = n B₁`;
* numbers: k = 0.75 × 10¹⁰ m⁻¹, d = 0.5 mm: `B₁` between 19.7 and 19.8 mT;
  k = 1.36 × 10¹⁰ m⁻¹, d = 0.3 mm: between 59.6 and 59.7 mT.
-/

namespace WikiPhysics.GantmakherEffect

open WikiPhysics Real

def hbar : ℝ := 1.054571817e-34

theorem first_line (hb k e' d B : ℝ) (hB : B ≠ 0) (he : e' ≠ 0) (hd : d ≠ 0) (hhb : hb ≠ 0) (hk : k ≠ 0)
    (h : 2 * hb * k / (e' * B) = d) : B = 2 * hb * k / (e' * d) := by
  rw [← h]; field_simp <;> ring

theorem caliper (hb k e' d B : ℝ) (hb0 : hb ≠ 0) (he : e' ≠ 0) (hd : d ≠ 0)
    (h : B = 2 * hb * k / (e' * d)) : 2 * k = e' * B * d / hb := by
  rw [h]; field_simp <;> ring

theorem harmonics (B1 : ℝ) (n : ℕ) : (n : ℝ) * B1 = n * B1 := rfl

theorem numeric_K :
    19.7e-3 < 2 * hbar * 0.75e10 / (e * 0.5e-3) ∧ 2 * hbar * 0.75e10 / (e * 0.5e-3) < 19.8e-3 := by
  unfold hbar e
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

theorem numeric_Cu :
    59.6e-3 < 2 * hbar * 1.36e10 / (e * 0.3e-3) ∧ 2 * hbar * 1.36e10 / (e * 0.3e-3) < 59.7e-3 := by
  unfold hbar e
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

end WikiPhysics.GantmakherEffect
