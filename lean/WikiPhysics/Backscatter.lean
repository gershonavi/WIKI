import WikiPhysics.Basic

/-!
# Backscatter — the Rutherford backscattering kinematic factor

A projectile of mass M₁ scattered elastically straight back (θ = 180°) from a target atom
of mass M₂ at rest keeps the fraction K = ((M₂ − M₁)/(M₂ + M₁))² of its energy
(conservation of energy and momentum). Measuring E₁ = K E₀ identifies the target atom.

* Experimental axioms (atomic masses, AME/CODATA): ⁴He 4.00260325413 u, ¹⁹⁷Au 196.96656879 u,
  ²⁸Si 27.97692653 u, each with *our* bar ± 10⁻⁶ u (far wider than the real uncertainties).
* **Propagation only** (no RBS spectrum is checked):
  - `K_gold`: for all masses in the bars, K(He on Au) lies in 0.9218–0.9220;
  - `K_silicon`: K(He on Si) lies in 0.5619–0.5621;
  - `elements_resolved`: a 2 MeV beam therefore returns at least 0.71 MeV more energy from gold
    than from silicon.
-/

namespace WikiPhysics.Backscatter

noncomputable def kin (m1 m2 : ℝ) : ℝ := ((m2 - m1) / (m2 + m1)) ^ 2

def barHe : Bar := ⟨4.00260325413 - 1e-6, 4.00260325413 + 1e-6⟩
def barAu : Bar := ⟨196.96656879 - 1e-6, 196.96656879 + 1e-6⟩
def barSi : Bar := ⟨27.97692653 - 1e-6, 27.97692653 + 1e-6⟩
axiom mHe : ℝ
axiom mAu : ℝ
axiom mSi : ℝ
axiom mHe_measured : barHe.mem mHe
axiom mAu_measured : barAu.mem mAu
axiom mSi_measured : barSi.mem mSi

/-- (M₂ − M₁)/(M₂ + M₁) for masses in given ranges. -/
theorem ratio_bounds (a b : ℝ) (lo hi : ℝ) (ha : 0 < a) (hb : 0 < b)
    (h1 : lo * (b + a) < b - a) (h2 : b - a < hi * (b + a)) :
    lo < (b - a) / (b + a) ∧ (b - a) / (b + a) < hi := by
  constructor
  · rw [lt_div_iff₀ (by linarith)]; linarith
  · rw [div_lt_iff₀ (by linarith)]; linarith

theorem K_gold (a b : ℝ) (ha : barHe.mem a) (hb : barAu.mem b) :
    0.9218 < kin a b ∧ kin a b < 0.9220 := by
  obtain ⟨a1, a2⟩ := ha
  obtain ⟨b1, b2⟩ := hb
  norm_num [barHe, barAu] at a1 a2 b1 b2
  obtain ⟨r1, r2⟩ := ratio_bounds a b 0.96016 0.96018 (by linarith) (by linarith)
    (by nlinarith) (by nlinarith)
  unfold kin
  constructor <;> nlinarith

theorem K_silicon (a b : ℝ) (ha : barHe.mem a) (hb : barSi.mem b) :
    0.5619 < kin a b ∧ kin a b < 0.5621 := by
  obtain ⟨a1, a2⟩ := ha
  obtain ⟨b1, b2⟩ := hb
  norm_num [barHe, barSi] at a1 a2 b1 b2
  obtain ⟨r1, r2⟩ := ratio_bounds a b 0.74966 0.74970 (by linarith) (by linarith)
    (by nlinarith) (by nlinarith)
  unfold kin
  constructor <;> nlinarith

theorem elements_resolved (a b c : ℝ) (ha : barHe.mem a) (hb : barAu.mem b) (hc : barSi.mem c) :
    0.71 < 2 * kin a b - 2 * kin a c := by
  have g := K_gold a b ha hb
  have s := K_silicon a c ha hc
  linarith [g.1, s.2]

end WikiPhysics.Backscatter
