import WikiPhysics.Basic

/-!
# Nuclear shell model (מודל הקליפות הגרעיני)

Checks of the counting and of the single-particle formulas in the article.

Exact counting:
* `ho_shell_count`: the number of ways to write `N = n_x + n_y + n_z` (n_i ≥ 0) is
  `(N+1)(N+2)/2`; checked for N = 0…6 by `decide` on an explicit enumeration;
* `ho_cumulative`: `∑_{N=0}^{k} (N+1)(N+2) = (k+1)(k+2)(k+3)/3` for all k (induction),
  giving 2, 8, 20, 40, 70, 112, 168;
* `ell_content`: in HO shell N the orbital momenta are `ℓ = N, N−2, …`, and
  `∑ 2(2ℓ+1) = (N+1)(N+2)`, checked for N = 0…6;
* `magic_sums`: with the spin–orbit intruders the cumulative counts are
  2, 8, 20, 28, 50, 82, 126 (explicit sums of 2j+1);
* `ls_values`: `⟨ℓ·s⟩ = [j(j+1) − ℓ(ℓ+1) − 3/4]/2` equals `ℓ/2` for `j = ℓ+½` and
  `−(ℓ+1)/2` for `j = ℓ−½`; their difference is `(2ℓ+1)/2`;
* `schmidt_plus`, `schmidt_minus`: with `g_j = g_ℓ ± (g_s − g_ℓ)/(2ℓ+1)` the moments
  `μ = g_j j` are `j g_ℓ + (g_s − g_ℓ)/2` and `j g_ℓ − (g_s − g_ℓ) j/(2j+2)`.

Numbers:
* `schmidt_17O`: neutron `d₅/₂` with `g_s = −3.82608545`: `μ = g_s/2 ∈ (−1.914, −1.912)`;
* `hbar_omega_Pb`: `41 A^{−1/3}` for A = 208 lies in (6.91, 6.93) MeV (stated via cubes).

Experiment (one axiom):
* `mu_17O`: the measured magnetic moment of ¹⁷O, −1.89379 μ_N (from memory); the bar
  `[−1.900, −1.888]` is **ours**. `schmidt_17O_outside_error_bar`: the Schmidt value lies
  outside the bar (configuration mixing and meson currents are not in the single-particle
  model), but `schmidt_17O_within_two_percent`.
-/

namespace WikiPhysics.NuclearShellModel

noncomputable section

/-- Number of `(n_x, n_y, n_z)` with sum `N`, by enumeration. -/
def hoCount (N : ℕ) : ℕ :=
  ((List.range (N + 1)).flatMap fun a => (List.range (N + 1)).map fun b => (a, b)).countP
    (fun p => p.1 + p.2 ≤ N)

theorem ho_shell_count : ∀ N, N < 7 → 2 * hoCount N = (N + 1) * (N + 2) := by decide

theorem ho_cumulative (k : ℕ) :
    3 * (∑ N ∈ Finset.range (k + 1), (N + 1) * (N + 2)) = (k + 1) * (k + 2) * (k + 3) := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem ho_cumulative_values :
    (List.range 7).map (fun k => (k + 1) * (k + 2) * (k + 3) / 3) = [2, 8, 20, 40, 70, 112, 168] := by
  decide

/-- `∑_{ℓ = N, N−2, …} 2(2ℓ+1)`. -/
def ellSum (N : ℕ) : ℕ := ((List.range (N + 1)).filter (fun l => (N - l) % 2 == 0)).foldr
  (fun l acc => 2 * (2 * l + 1) + acc) 0

theorem ell_content : ∀ N, N < 7 → ellSum N = (N + 1) * (N + 2) := by decide

theorem magic_sums :
    (2 : ℕ) = 2 ∧ 2 + (4 + 2) = 8 ∧ 8 + (6 + 2 + 4) = 20 ∧ 20 + 8 = 28 ∧
    28 + (4 + 6 + 2) + 10 = 50 ∧ 50 + (8 + 6 + 4 + 2) + 12 = 82 ∧
    82 + (10 + 8 + 6 + 4 + 2) + 14 = 126 := by decide

theorem ls_values (l : ℝ) :
    ((l + 1 / 2) * (l + 3 / 2) - l * (l + 1) - 3 / 4) / 2 = l / 2 ∧
    ((l - 1 / 2) * (l + 1 / 2) - l * (l + 1) - 3 / 4) / 2 = -(l + 1) / 2 ∧
    l / 2 - (-(l + 1) / 2) = (2 * l + 1) / 2 := by
  refine ⟨by ring, by ring, by ring⟩

theorem schmidt_plus (l gl gs : ℝ) (hl : 2 * l + 1 ≠ 0) :
    (gl + (gs - gl) / (2 * l + 1)) * (l + 1 / 2) = (l + 1 / 2) * gl + (gs - gl) / 2 := by
  first | (field_simp; ring) | field_simp

theorem schmidt_minus (l gl gs : ℝ) (hl : 2 * l + 1 ≠ 0) :
    (gl - (gs - gl) / (2 * l + 1)) * (l - 1 / 2)
      = (l - 1 / 2) * gl - (gs - gl) * (l - 1 / 2) / (2 * (l - 1 / 2) + 2) := by
  have h2 : 2 * (l - 1 / 2) + 2 = 2 * l + 1 := by ring
  rw [h2]
  first | (field_simp; ring) | field_simp

theorem schmidt_17O : (-1.914 : ℝ) < -3.82608545 / 2 ∧ (-3.82608545 : ℝ) / 2 < -1.912 := by
  norm_num

theorem hbar_omega_Pb : (6.91 : ℝ) ^ 3 * 208 < 41 ^ 3 ∧ (41 : ℝ) ^ 3 < 6.93 ^ 3 * 208 := by
  norm_num

/-- Measured magnetic moment of ¹⁷O in nuclear magnetons. -/
axiom mu_17O : ℝ
axiom mu_17O_bar : (-1.900 : ℝ) ≤ mu_17O ∧ mu_17O ≤ -1.888

theorem schmidt_17O_outside_error_bar : -3.82608545 / 2 < mu_17O := by
  have := mu_17O_bar; linarith

theorem schmidt_17O_within_two_percent : |(-3.82608545 / 2 : ℝ) - mu_17O| < 0.02 * |mu_17O| := by
  have h := mu_17O_bar
  rw [abs_of_neg (show mu_17O < 0 by linarith), abs_lt]
  constructor <;> linarith

end

end WikiPhysics.NuclearShellModel
