import WikiPhysics.Basic

/-!
# Tunnelling paradox (פרדוקס המנהור)

**No experimental axiom**: the resolution is a theorem (uncertainty bound), and
the tunnelling-time experiments cited in the article measure delays under
conditions (photons in mirrors, atoms in optical barriers) not modelled here.

Checks:
* `measurement_energy`: with `κ² = 2m(V − E)/ħ²` and `Δx = 1/(2κ)`,
  `(ħ/(2Δx))²/(2m) = V − E` — the minimal energy imparted by locating the
  particle within the penetration depth is exactly the missing kinetic energy;
* `hartman_limit`: with `ħ²k²/2m = E`, `2m/(ħ k κ)` at `k = κ` equals `ħ/E`;
* `numbers`: for an electron at 1 eV, `ħ/E = 6.582e-16 s` (from exact `h`, `e`:
  `ħ/e` between 6.5821e-16 and 6.5822e-16 s), and the apparent speeds
  `10 nm/τ` and `1 μm/τ` (with `τ = 6.582e-16 s`) exceed 1.5e7 m/s and 1.5e9 m/s.
-/

namespace WikiPhysics.TunnelParadox

open WikiPhysics

theorem measurement_energy (hb m κ V E : ℝ) (hhb : hb ≠ 0) (hm : m ≠ 0) (hκ : κ ≠ 0)
    (h : κ ^ 2 = 2 * m * (V - E) / hb ^ 2) :
    (hb / (2 * (1 / (2 * κ)))) ^ 2 / (2 * m) = V - E := by
  have e1 : hb / (2 * (1 / (2 * κ))) = hb * κ := by field_simp
  rw [e1, mul_pow, h]
  field_simp

theorem hartman_limit (hb m k E : ℝ) (hhb : hb ≠ 0) (hm : m ≠ 0) (hk : k ≠ 0) (hE : E ≠ 0)
    (h : hb ^ 2 * k ^ 2 / (2 * m) = E) : 2 * m / (hb * k * k) = hb / E := by
  rw [← h]
  first | (field_simp; ring) | field_simp

theorem numbers :
    6.5821e-16 < h / (2 * Real.pi) / e ∧ h / (2 * Real.pi) / e < 6.5822e-16 ∧
    1.5e7 < (10e-9:ℝ) / 6.582e-16 ∧ 1.5e9 < (1e-6:ℝ) / 6.582e-16 := by
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  have hp : 0 < Real.pi := Real.pi_pos
  have he : (0:ℝ) < e := by unfold e; norm_num
  refine ⟨?_, ?_, by norm_num, by norm_num⟩
  · rw [div_div, lt_div_iff₀ (by positivity)]; unfold h e; nlinarith
  · rw [div_div, div_lt_iff₀ (by positivity)]; unfold h e; nlinarith

end WikiPhysics.TunnelParadox
