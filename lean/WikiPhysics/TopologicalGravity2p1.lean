import WikiPhysics.Basic

/-!
# (2+1)-dimensional topological gravity — no gravitons, conical defects and BTZ entropy

* Experimental axiom: Newton's constant, G = (6.67430 ± 0.00015)·10⁻¹¹ m³ kg⁻¹ s⁻² (CODATA 2018).
  In 2+1 dimensions a point mass produces a conical deficit δ = 8πGm/c² (per unit length in the
  4D picture: a straight cosmic string of linear density μ has δ = 8πGμ/c²).
* Within: for μ = 10²¹ kg/m and every G in the bar (π between 3.14159 and 3.1416 as a hypothesis),
  δ = 8πGμ/c² lies in (1.8664 ± 0.0001)·10⁻⁵ rad. This propagates the CODATA bar through the
  formula; it is not an independent test of the formula.
* Excluded: half the deficit (4πGμ/c²) and the Newtonian expectation 0.
* Calculations: graviton polarisations D(D−3)/2 vanish for D = 3; Riemann and Ricci have the same
  number of components n²(n²−1)/12 = n(n+1)/2 only for n = 3; BTZ horizon r₊² = 8GMℓ²;
  Bekenstein–Hawking entropy equals the Cardy entropy with the Brown–Henneaux central charge
  c = 3ℓ/(2G) (checked by squaring, for all positive ℓ, M, G).
-/

namespace WikiPhysics.TopologicalGravity2p1

axiom bigG : ℝ
axiom codata2018_G : (pm 6.67430e-11 0.00015e-11).mem bigG

/-- Conical deficit of a cosmic string, μ = 10²¹ kg/m, c = 299792458 m/s. -/
theorem deficit_within_error_bar (p g : ℝ) (hp : 3.14159 < p ∧ p < 3.1416)
    (hg : (pm 6.67430e-11 0.00015e-11).mem g) :
    (pm 1.8664e-5 0.0001e-5).mem (8 * p * g * 1e21 / 299792458 ^ 2) := by
  unfold pm Bar.mem at *
  obtain ⟨h1, h2⟩ := hp
  obtain ⟨h3, h4⟩ := hg
  have hpg : 0 < p * g := mul_pos (by linarith) (by linarith)
  constructor
  · rw [le_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_le_iff₀ (by norm_num)]; nlinarith

theorem half_deficit_excluded : ¬ (pm 1.8664e-5 0.0001e-5).mem (0.9332e-5 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨h, _⟩; norm_num at h

theorem newtonian_zero_excluded : ¬ (pm 1.8664e-5 0.0001e-5).mem (0 : ℝ) := by
  unfold pm Bar.mem; rintro ⟨h, _⟩; norm_num at h

/-- Graviton polarisations D(D−3)/2: none in D = 3, two in D = 4. -/
theorem no_gravitons_3d : (3 : ℕ) * (3 - 3) / 2 = 0 := by norm_num
theorem two_gravitons_4d : (4 : ℕ) * (4 - 3) / 2 = 2 := by norm_num

/-- Riemann n²(n²−1)/12 vs Ricci n(n+1)/2: 6 = 6 for n = 3, 20 ≠ 10 for n = 4. -/
theorem riemann_eq_ricci_3 : (3 : ℕ) ^ 2 * (3 ^ 2 - 1) / 12 = 3 * (3 + 1) / 2 := by norm_num
theorem riemann_4 : (4 : ℕ) ^ 2 * (4 ^ 2 - 1) / 12 = 20 := by norm_num

/-- BTZ (J = 0): the squared Bekenstein–Hawking entropy (2π r₊/(4G))² with r₊² = 8GMℓ² equals the
squared Cardy entropy (4π)²·(c/6)·(ℓM/2) with c = 3ℓ/(2G). -/
theorem btz_cardy_matches_area (l M G p : ℝ) (hG : G ≠ 0) :
    (2 * p / (4 * G)) ^ 2 * (8 * G * M * l ^ 2) =
      (4 * p) ^ 2 * ((3 * l / (2 * G)) / 6 * (l * M / 2)) := by
  field_simp; ring

/-- Brown–Henneaux: c = 24k (Witten's extremal CFTs) means ℓ/G = 16k; for k = 1, ℓ/G = 16. -/
theorem brown_henneaux_k1 : (3 : ℝ) * 16 / 2 = 24 := by norm_num

/-- Monster moonshine: the first coefficient of j(τ) − 744 is 196884 = 196883 + 1. -/
theorem moonshine : (196884 : ℕ) = 196883 + 1 := by norm_num

end WikiPhysics.TopologicalGravity2p1
