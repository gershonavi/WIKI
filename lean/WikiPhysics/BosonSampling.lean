import WikiPhysics.Basic

/-!
# Boson sampling (דגימת בוזונים)

**No experimental axiom**: the large experiments (Jiuzhang, Borealis) report
samples and runtime claims, not a single quantity with an error bar that a
theory here would predict; the classical-hardness statements are conjectures
in complexity theory and are not formalised.

Exact checks:
* the 2×2 permanent `a d + b c` and determinant `a d − b c`;
* Hong–Ou–Mandel for the balanced beam splitter `(1/√2)[[1,1],[1,−1]]`:
  permanent 0 (bosons never give a coincidence), `|det|² = 1` (fermions always
  do), and distinguishable particles give `perm(|U|²) = 1/2`;
* bunched outputs: `P(2,0) = |perm|²/2! = 1/2`, so `P(2,0) + P(0,2) + P(1,1) = 1`;
* the number of output patterns for the 3-photon tritter, and Ryser's cost `50 · 2⁵⁰ = 56 294 995 342 131 200`;
* scattershot example: `C(20, 5) = 15504`.
-/

namespace WikiPhysics.BosonSampling

def perm2 (a b c d : ℝ) : ℝ := a * d + b * c
def det2 (a b c d : ℝ) : ℝ := a * d - b * c

/-- Beam splitter entries `s = 1/√2`. -/
theorem hom_bosons (s : ℝ) : perm2 s s s (-s) = 0 := by unfold perm2; ring

theorem hom_fermions (s : ℝ) (hs : s ^ 2 = 1 / 2) : (det2 s s s (-s)) ^ 2 = 1 := by
  unfold det2; nlinarith [hs]

theorem hom_distinguishable (s : ℝ) (hs : s ^ 2 = 1 / 2) :
    perm2 (s ^ 2) (s ^ 2) (s ^ 2) ((-s) ^ 2) = 1 / 2 := by
  unfold perm2; rw [neg_sq, hs]; norm_num

theorem hom_total (s : ℝ) (hs : s ^ 2 = 1 / 2) :
    (perm2 s s s s) ^ 2 / 2 + (perm2 s s s s) ^ 2 / 2 + (perm2 s s s (-s)) ^ 2 = 1 := by
  unfold perm2
  have : (s * s + s * s) ^ 2 = 1 := by nlinarith [hs]
  nlinarith [this]

theorem ryser_cost : (50 : ℕ) * 2 ^ 50 = 56294995342131200 := by norm_num

theorem scattershot_count : Nat.choose 20 5 = 15504 := by decide

/-- Three photons in three modes: `C(3+3-1, 3) = 10` output patterns, of which
`C(3,3) = 1` is collision-free (the tritter example). -/
theorem tritter_patterns : Nat.choose 5 3 = 10 ∧ Nat.choose 3 3 = 1 := by decide

end WikiPhysics.BosonSampling
