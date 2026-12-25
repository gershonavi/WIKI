import WikiPhysics.Basic

/-!
# Point-contact spectroscopy (ספקטרוסקופיית מגע נקודתי)

No experimental axiom. The Fermi wave number of copper (1.36 × 10¹⁰ m⁻¹) and the contact radius
5 nm are input numbers.

Exact checks:
* free electrons: `ρ l = ħ k_F/(n e²)` with `n = k_F³/(3π²)` gives `ρ l = 3π² ħ/(e² k_F²)`;
* Sharvin resistance `R_S = 4ρl/(3π a²)` then equals `4πħ/(e² k_F² a²)`, i.e.
  `(h/2e²)·(2/(k_F a))²` with `h = 2πħ` — the Landauer form with `(k_F a/2)²` channels;
* copper contact of radius 5 nm: `R_S` between 11.1 and 11.2 Ω (e exact, π bounds);
* energy resolution of the second derivative from thermal smearing, `5.44 k_B T` at 1.5 K:
  between 0.703 and 0.704 meV;
* Blonder–Tinkham–Klapwijk at zero barrier: inside the gap `A = 1`, `B = 0`, so `G_NS/G_NN = 1 + A − B = 2`.
-/

namespace WikiPhysics.PointContactSpectroscopy

open WikiPhysics Real

def hbar : ℝ := 1.054571817e-34

theorem rho_l (hb k e' : ℝ) (hk : k ≠ 0) (he : e' ≠ 0) :
    hb * k / (k ^ 3 / (3 * π ^ 2) * e' ^ 2) = 3 * π ^ 2 * hb / (e' ^ 2 * k ^ 2) := by
  have hpi : π ≠ 0 := Real.pi_pos.ne'
  field_simp <;> ring

theorem sharvin (hb k e' a : ℝ) (hk : k ≠ 0) (he : e' ≠ 0) (ha : a ≠ 0) :
    4 * (3 * π ^ 2 * hb / (e' ^ 2 * k ^ 2)) / (3 * π * a ^ 2) = 4 * π * hb / (e' ^ 2 * k ^ 2 * a ^ 2) ∧
      4 * π * hb / (e' ^ 2 * k ^ 2 * a ^ 2) = (2 * π * hb) / (2 * e' ^ 2) * (2 / (k * a)) ^ 2 := by
  have hpi : π ≠ 0 := Real.pi_pos.ne'
  constructor
  · field_simp <;> ring
  · field_simp <;> ring

theorem copper_contact :
    11.1 < 4 * π * hbar / (e ^ 2 * (1.36e10) ^ 2 * (5e-9) ^ 2) ∧
      4 * π * hbar / (e ^ 2 * (1.36e10) ^ 2 * (5e-9) ^ 2) < 11.2 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  unfold hbar e
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith

theorem thermal_resolution :
    0.703e-3 < 5.44 * (kB * 1.5) / e ∧ 5.44 * (kB * 1.5) / e < 0.704e-3 := by
  unfold kB e
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

theorem btk_zero_barrier : (1 : ℝ) + 1 - 0 = 2 := by norm_num

end WikiPhysics.PointContactSpectroscopy
