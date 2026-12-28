import WikiPhysics.Basic

/-!
# Biological network — רשת ביולוגית

* No experimental axiom: exact counts for a six-node example network and given numbers.
* `adj` is the example: triangle ABC, edge CD, edges DE and DF (A..F = 0..5).
  `degrees`, `edges`, `triangles`, `distance_sum` are decided from it (`dist3` counts walks of length ≤ 1, 2, 3).
* `modularity`: Q = 23/72. `growth`: K = k² = m² t/t₀ satisfies K' = K/t, which is k' = k/(2t).
* `hubs`, `mean_degree`, `self_edges`, `may_stable`, `may_unstable`: worked numbers.
* Not proved: May's criterion itself, and the literature data.
-/

namespace WikiPhysics.BiologicalNetwork

def adj (i j : Fin 6) : Bool :=
  let e := (min i.val j.val, max i.val j.val)
  e == (0, 1) || e == (0, 2) || e == (1, 2) || e == (2, 3) || e == (3, 4) || e == (3, 5)

def deg (i : Fin 6) : ℕ := (Finset.univ.filter (fun j => adj i j = true)).card

theorem degrees : deg 0 = 2 ∧ deg 1 = 2 ∧ deg 2 = 3 ∧ deg 3 = 3 ∧ deg 4 = 1 ∧ deg 5 = 1 := by decide

theorem edges : deg 0 + deg 1 + deg 2 + deg 3 + deg 4 + deg 5 = 2 * 6 := by decide

def dist3 (i j : Fin 6) : ℕ :=
  if i = j then 0 else if adj i j then 1
  else if (Finset.univ.filter (fun k => adj i k = true ∧ adj k j = true)).card > 0 then 2 else 3

theorem distance_sum : dist3 0 1 + dist3 0 2 + dist3 0 3 + dist3 0 4 + dist3 0 5 + dist3 1 2 + dist3 1 3
    + dist3 1 4 + dist3 1 5 + dist3 2 3 + dist3 2 4 + dist3 2 5 + dist3 3 4 + dist3 3 5 + dist3 4 5 = 28 := by
  decide

theorem triangle : adj 0 1 = true ∧ adj 1 2 = true ∧ adj 0 2 = true ∧ adj 2 4 = false ∧ adj 4 5 = false := by decide

theorem modularity : ((3 / 6 - (7 / 12) ^ 2) + (2 / 6 - (5 / 12) ^ 2) : ℚ) = 23 / 72 := by norm_num

noncomputable section

theorem growth (m t0 t : ℝ) (ht : t ≠ 0) :
    HasDerivAt (fun s => m ^ 2 / t0 * s) ((m ^ 2 / t0 * t) / t) t := by
  have h : HasDerivAt (fun s => m ^ 2 / t0 * s) (m ^ 2 / t0 * 1) t := (hasDerivAt_id t).const_mul _
  have h2 : m ^ 2 / t0 * t / t = m ^ 2 / t0 * 1 := by rw [mul_div_assoc, div_self ht]
  rw [h2]; exact h

theorem hubs : (2 / 20 : ℝ) ^ 2 = 0.01 := by norm_num

theorem mean_degree : (12.7 : ℝ) < 2 * 52600 / 8275 ∧ 2 * 52600 / 8275 < (12.72 : ℝ) := by constructor <;> norm_num

theorem self_edges : (1.22 : ℝ) < 519 * (424 / 424 ^ 2) ∧ 519 * (424 / 424 ^ 2) < (1.23 : ℝ) := by
  constructor <;> norm_num

theorem may_stable : (0.2 : ℝ) ^ 2 * (100 * 0.1) < 1 := by norm_num
theorem may_unstable : 1 < (0.2 : ℝ) ^ 2 * (400 * 0.1) := by norm_num

theorem pairs : 8275 * 8274 / 2 = 34233675 := by norm_num

end

end WikiPhysics.BiologicalNetwork
