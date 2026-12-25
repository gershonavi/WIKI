import WikiPhysics.Basic

/-!
# Hartree–Fock–Bogoliubov method (שיטת הרטרי–פוק–בוגוליובוב)

**No experimental axiom.** HFB is a variational many-body method; its outputs are compared
with nuclear masses and spectra through effective interactions with many fitted
parameters, not through a single number. The file checks the algebra used in the article:
* BCS/HFB occupation amplitudes `u² = ½(1 + ξ/E)`, `v² = ½(1 − ξ/E)` with
  `E² = ξ² + Δ²`: `u² + v² = 1` (canonical transformation) and `(2uv)² = Δ²/E²`;
* degenerate shell with `Ω` pair states, `N` particles and constant pairing `G`:
  `v² = N/(2Ω)` and the gap `Δ = GΩuv` satisfy `Δ² = (G²/4) N (2Ω − N)`;
  for `Ω = N = 6`, `Δ² = 9G²`;
* particle-number fluctuation of the BCS state: `4Ω u²v² = N(2Ω − N)/Ω` (= 6 for `Ω = N = 6`).
-/

namespace WikiPhysics.HartreeFockBogoliubov

theorem unitarity (ξ E : ℝ) : (1 / 2) * (1 + ξ / E) + (1 / 2) * (1 - ξ / E) = 1 := by ring

theorem two_uv_sq (ξ Δ E : ℝ) (hE : E ≠ 0) (h : E ^ 2 = ξ ^ 2 + Δ ^ 2) :
    4 * ((1 / 2) * (1 + ξ / E)) * ((1 / 2) * (1 - ξ / E)) = Δ ^ 2 / E ^ 2 := by
  have : 4 * ((1 / 2) * (1 + ξ / E)) * ((1 / 2) * (1 - ξ / E)) = 1 - ξ ^ 2 / E ^ 2 := by ring
  rw [this, eq_div_iff (pow_ne_zero 2 hE), sub_mul, div_mul_cancel₀ _ (pow_ne_zero 2 hE)]
  linarith

theorem gap_degenerate_shell (G Ω N : ℝ) (hΩ : Ω ≠ 0) :
    (G * Ω) ^ 2 * ((N / (2 * Ω)) * (1 - N / (2 * Ω))) = G ^ 2 / 4 * (N * (2 * Ω - N)) := by
  field_simp
  ring

theorem gap_example (G : ℝ) : G ^ 2 / 4 * (6 * (2 * 6 - 6)) = 9 * G ^ 2 := by ring

theorem number_fluctuation (Ω N : ℝ) (hΩ : Ω ≠ 0) :
    4 * Ω * ((N / (2 * Ω)) * (1 - N / (2 * Ω))) = N * (2 * Ω - N) / Ω := by
  field_simp
  ring

theorem fluctuation_example : (6:ℝ) * (2 * 6 - 6) / 6 = 6 := by norm_num

end WikiPhysics.HartreeFockBogoliubov
