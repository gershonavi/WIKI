import WikiPhysics.Basic

/-!
# Fiber bundle (אגד סיבים)

* `mobius_zero`: a continuous section of the Möbius band (`s 1 = −s 0`) vanishes somewhere; `cylinder_section`: the cylinder
  has a section without zeros; `cos_section`: the worked example;
* `two_flips`: changing the coordinates on one arc multiplies both transition functions, so their product is unchanged;
* `cocycle_inverse`: the cocycle rule implies `g_ba = g_ab⁻¹`;
* `hopf_sphere`, `hopf_phase`: the Hopf map lands on the unit sphere and does not see a common phase;
* `winding`: `exp(2π i n) = 1` for every integer `n`; `dirac`: from `qΦ/ħ = 2πn` to `qΦ = nh`;
* `flux`: `h/e` and `h/2e` with the exact SI constants.

No experimental axiom: the statements are topological, and magnetic monopoles have not been observed.
Not checked: that the Chern number classifies circle bundles, Ehresmann's theorem, the quantum Hall statement.
-/

namespace WikiPhysics.FiberBundle

noncomputable section

open Real

theorem mobius_zero (s : ℝ → ℝ) (hs : Continuous s) (h : s 1 = -s 0) : ∃ t ∈ Set.Icc (0 : ℝ) 1, s t = 0 := by
  have c : ContinuousOn s (Set.Icc 0 1) := hs.continuousOn
  rcases le_total (s 0) 0 with h0 | h0
  · have m : (0 : ℝ) ∈ Set.Icc (s 0) (s 1) := ⟨h0, by linarith⟩
    obtain ⟨t, ht, e⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) c m
    exact ⟨t, ht, e⟩
  · have m : (0 : ℝ) ∈ Set.Icc (s 1) (s 0) := ⟨by linarith, h0⟩
    obtain ⟨t, ht, e⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) c m
    exact ⟨t, ht, e⟩

theorem cylinder_section : ∃ s : ℝ → ℝ, Continuous s ∧ s 1 = s 0 ∧ ∀ t, s t ≠ 0 :=
  ⟨fun _ => 1, continuous_const, rfl, fun _ => one_ne_zero⟩

theorem cos_section : cos (π * 1) = -cos (π * 0) ∧ cos (π * (1 / 2)) = 0 := by
  constructor
  · simp
  · rw [show π * (1 / 2) = π / 2 by ring, Real.cos_pi_div_two]

theorem two_flips (a b ε : ℝ) (h : ε ^ 2 = 1) : (ε * a) * (ε * b) = a * b := by
  calc (ε * a) * (ε * b) = ε ^ 2 * (a * b) := by ring
    _ = a * b := by rw [h, one_mul]

theorem cocycle_inverse {G : Type*} [Group G] (gab gba gaa : G) (h1 : gaa = 1) (h2 : gab * gba = gaa) :
    gba = gab⁻¹ := by
  rw [h1] at h2
  exact eq_inv_of_mul_eq_one_right h2

/-- `z₁ = a + ib`, `z₂ = c + id`; the three components of `(2 z₁ conj z₂, |z₁|² − |z₂|²)` -/
def hopf (a b c d : ℝ) : ℝ × ℝ × ℝ := (2 * (a * c + b * d), 2 * (b * c - a * d), a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2)

theorem hopf_sphere (a b c d : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1) :
    (hopf a b c d).1 ^ 2 + (hopf a b c d).2.1 ^ 2 + (hopf a b c d).2.2 ^ 2 = 1 := by
  have e : (hopf a b c d).1 ^ 2 + (hopf a b c d).2.1 ^ 2 + (hopf a b c d).2.2 ^ 2
      = (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) ^ 2 := by
    unfold hopf; ring
  rw [e, h]; norm_num

/-- multiplying both by the phase `u + iv` -/
theorem hopf_phase (a b c d u v : ℝ) (h : u ^ 2 + v ^ 2 = 1) :
    hopf (u * a - v * b) (u * b + v * a) (u * c - v * d) (u * d + v * c) = hopf a b c d := by
  have k : ∀ X : ℝ, (u ^ 2 + v ^ 2) * X = X := fun X => by rw [h, one_mul]
  unfold hopf
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show 2 * ((u * a - v * b) * (u * c - v * d) + (u * b + v * a) * (u * d + v * c)) = 2 * (a * c + b * d)
    rw [← k (2 * (a * c + b * d))]; ring
  · show 2 * ((u * b + v * a) * (u * c - v * d) - (u * a - v * b) * (u * d + v * c)) = 2 * (b * c - a * d)
    rw [← k (2 * (b * c - a * d))]; ring
  · show (u * a - v * b) ^ 2 + (u * b + v * a) ^ 2 - (u * c - v * d) ^ 2 - (u * d + v * c) ^ 2
      = a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2
    rw [← k (a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2)]; ring

theorem winding (n : ℤ) : Complex.exp (n * (2 * π * Complex.I)) = 1 := Complex.exp_int_mul_two_pi_mul_I n

theorem dirac (q Φ hb n : ℝ) (h0 : hb ≠ 0) (h : q * Φ / hb = 2 * π * n) : q * Φ = n * (2 * π * hb) := by
  rw [div_eq_iff h0] at h
  rw [h]; ring

theorem flux : (4.13e-15 : ℝ) < WikiPhysics.h / WikiPhysics.e ∧ WikiPhysics.h / WikiPhysics.e < (4.14e-15 : ℝ) ∧
    (2.067e-15 : ℝ) < WikiPhysics.h / (2 * WikiPhysics.e) ∧
    WikiPhysics.h / (2 * WikiPhysics.e) < (2.068e-15 : ℝ) := by
  unfold WikiPhysics.h WikiPhysics.e; norm_num

end

end WikiPhysics.FiberBundle
