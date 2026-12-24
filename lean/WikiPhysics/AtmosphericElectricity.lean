import WikiPhysics.Basic

/-!
# Atmospheric electricity — Earth's surface charge and the Schumann resonance

* Axioms (typical observed values; the bars are ours):
  fair-weather surface field E = 100 ± 20 V/m; fundamental Schumann resonance f₁ = 7.83 ± 0.10 Hz.
* Propagated: the Earth's surface charge Q = ε₀ E · 4π R² (R = 6.371 × 10⁶ m, exact here)
  lies in [3.6, 5.5] × 10⁵ C. Propagation only.
* Exclusion: the ideal lossless-cavity value f₁ = (c/2πR)√2 ≈ 10.6 Hz is outside the observed
  bar — the real Earth–ionosphere cavity is lossy and the ionosphere is not a sharp mirror.
  Shown via squares: f₁² ≤ 7.93² < 2 (c/2πR)².
-/

namespace WikiPhysics.AtmosphericElectricity

def fairField : Bar := ⟨100 - 20, 100 + 20⟩
def schumann1 : Bar := ⟨7.83 - 0.10, 7.83 + 0.10⟩

axiom E : ℝ
axiom E_measured : fairField.mem E
axiom f₁ : ℝ
axiom f₁_measured : schumann1.mem f₁

noncomputable def surfaceCharge (e : ℝ) : ℝ := 8.8541878128e-12 * e * (4 * Real.pi * 6.371e6 ^ 2)

theorem charge_within (e : ℝ) (he : fairField.mem e) :
    (3.6e5 : ℝ) ≤ surfaceCharge e ∧ surfaceCharge e ≤ 5.5e5 := by
  obtain ⟨h1, h2⟩ := he
  have h1' : (100 - 20 : ℝ) ≤ e := h1
  have h2' : e ≤ (100 + 20 : ℝ) := h2
  have hp1 := Real.pi_gt_d2
  have hp2 := Real.pi_lt_d2
  unfold surfaceCharge
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left h1' Real.pi_pos.le,
    mul_le_mul_of_nonneg_left h2' Real.pi_pos.le]

/-- (c/2πR)² · 2 exceeds 7.93², so the ideal formula is excluded by the observed bar. -/
theorem ideal_cavity_excluded (f : ℝ) (hf : schumann1.mem f) :
    f ^ 2 < 2 * (299792458 / (2 * Real.pi * 6.371e6)) ^ 2 := by
  obtain ⟨h1, h2⟩ := hf
  have h1' : (7.83 - 0.10 : ℝ) ≤ f := h1
  have h2' : f ≤ (7.83 + 0.10 : ℝ) := h2
  have hp2 := Real.pi_lt_d2
  have hpos : (0 : ℝ) < 2 * Real.pi * 6.371e6 := by positivity
  have hq : (7.4 : ℝ) < 299792458 / (2 * Real.pi * 6.371e6) := by
    rw [lt_div_iff₀ hpos]; nlinarith
  have hf2 : f ^ 2 ≤ (7.93 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hq2 : (7.4 : ℝ) ^ 2 < (299792458 / (2 * Real.pi * 6.371e6)) ^ 2 :=
    pow_lt_pow_left₀ hq (by norm_num) (by norm_num)
  nlinarith

end WikiPhysics.AtmosphericElectricity
