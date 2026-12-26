import WikiPhysics.Basic

/-!
# θ–τ puzzle (פרדוקס תטא–טאו)

**No experimental axiom**: the parity arithmetic and kinematics are checked
(masses and branching fractions are PDG inputs).

* `two_pion_parity`: `(−1)²·(−1)^J = (−1)^J`, so `J = 0` gives `+1`;
* `three_pion_parity`: `(−1)³·(−1)^{0+0} = −1`;
* `no_overlap`: no `J` gives both `(−1)^J = −1` and `J = 0` (a `0⁻` state
  cannot decay to two pions with parity conserved);
* `q_values`: 219.130, 74.967, 84.153 MeV;
* `mode_ratio`: `20.67/5.583 ∈ (3.70, 3.71)`.
-/

namespace WikiPhysics.ThetaTauPuzzle

theorem two_pion_parity (J : ℕ) : ((-1 : ℤ)) ^ 2 * (-1) ^ J = (-1) ^ J := by ring

theorem three_pion_parity : ((-1 : ℤ)) ^ 3 * (-1) ^ (0 + 0) = -1 := by norm_num

theorem no_overlap : ¬ ((-1 : ℤ) ^ (0 : ℕ) = -1) := by norm_num

theorem q_values :
    (493.677 - 139.570 - 134.977 : ℝ) = 219.130 ∧ (493.677 - 3 * 139.570 : ℝ) = 74.967 ∧
    (493.677 - 139.570 - 2 * 134.977 : ℝ) = 84.153 := by norm_num

theorem mode_ratio : (3.70 : ℝ) < 20.67 / 5.583 ∧ (20.67 / 5.583 : ℝ) < 3.71 := by
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

end WikiPhysics.ThetaTauPuzzle
