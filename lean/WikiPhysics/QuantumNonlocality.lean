import WikiPhysics.Basic

/-!
# Quantum nonlocality (אי-מקומיות קוונטית)

* **CHSH, local bound.** For every deterministic local strategy (a₀, a₁, b₀, b₁ ∈ {±1}),
  E(0,0) + E(1,0) + E(0,1) − E(1,1) = a₀b₀ + a₁b₀ + a₀b₁ − a₁b₁ ∈ {−2, 2}.
* **CHSH game.** Classical win probability ≤ 3/4 (checked over all 16 strategies); quantum cos²(π/8) = (2+√2)/4,
  between 0.853 and 0.854.
* **PR box.** a ⊕ b = x·y with uniform marginals: CHSH = 4 and no signalling.
* **GHZ.** No ±1 assignment satisfies XXX = +1 and XYY = YXY = YYX = −1.
* **Hardy.** |⟨−−|ψ⟩|² = (1/(2√3))² = 1/12.
* **Experimental axiom.** Hensen et al., Nature 526 (2015) 682 (loophole-free, electron spins 1.3 km apart):
  S = 2.42 ± 0.20. The local bound 2 is excluded; the Tsirelson value 2√2 is outside the bar; a Werner state
  with visibility V = 0.89 (2√2·V) is inside.
-/

namespace WikiPhysics.QuantumNonlocality

def sgn (b : Bool) : ℤ := if b then -1 else 1

theorem chsh_local :
    ∀ a0 a1 b0 b1 : Bool,
      sgn a0 * sgn b0 + sgn a1 * sgn b0 + sgn a0 * sgn b1 - sgn a1 * sgn b1 = 2 ∨
      sgn a0 * sgn b0 + sgn a1 * sgn b0 + sgn a0 * sgn b1 - sgn a1 * sgn b1 = -2 := by
  decide

/-- Number of the four input pairs (x,y) won by a deterministic strategy: win iff a(x) xor b(y) = x ∧ y. -/
def wins (a0 a1 b0 b1 : Bool) : ℕ :=
  (if xor a0 b0 = false then 1 else 0) + (if xor a0 b1 = false then 1 else 0) +
  (if xor a1 b0 = false then 1 else 0) + (if xor a1 b1 = true then 1 else 0)

theorem chsh_game_classical : ∀ a0 a1 b0 b1 : Bool, wins a0 a1 b0 b1 ≤ 3 := by decide

theorem chsh_game_quantum : (0.853 : ℝ) < (2 + Real.sqrt 2) / 4 ∧ (2 + Real.sqrt 2) / 4 < 0.854 := by
  have h1 : (1.414 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : Real.sqrt 2 < 1.4143 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> linarith

/-- PR box: P(a,b|x,y) = 1/2 if a xor b = x and y. Correlator E(x,y) = Σ (−1)^(a+b) P. -/
noncomputable def pr (a b x y : Bool) : ℝ := if xor a b = (x && y) then 1 / 2 else 0

noncomputable def corr (x y : Bool) : ℝ :=
  pr false false x y + pr true true x y - pr false true x y - pr true false x y

theorem pr_chsh : corr false false + corr true false + corr false true - corr true true = 4 := by
  simp [corr, pr]; norm_num

theorem pr_no_signalling (a x y y' : Bool) : pr a false x y + pr a true x y = pr a false x y' + pr a true x y' := by
  cases a <;> cases x <;> cases y <;> cases y' <;> simp [pr]

theorem ghz_no_assignment :
    ∀ x1 x2 x3 y1 y2 y3 : Bool,
      ¬ (xor (xor x1 x2) x3 = false ∧ xor (xor x1 y2) y3 = true ∧ xor (xor y1 x2) y3 = true ∧
         xor (xor y1 y2) x3 = true) := by
  decide

theorem hardy : (1 / (2 * Real.sqrt 3)) ^ 2 = (1 / 12 : ℝ) := by
  rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-- Hensen et al. 2015. -/
axiom S : ℝ
axiom S_measured : (pm 2.42 0.20).mem S

theorem local_excluded : ¬ (pm 2.42 0.20).mem 2 := by
  rintro ⟨h1, h2⟩; revert h1 h2; norm_num

lemma sqrt2_bounds : (1.41421 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 1.41422 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem tsirelson_outside : ¬ (pm 2.42 0.20).mem (2 * Real.sqrt 2) := by
  obtain ⟨a, _⟩ := sqrt2_bounds
  rintro ⟨_, h2⟩
  have : 2 * Real.sqrt 2 ≤ (2.42 : ℝ) + 0.20 := h2
  linarith

theorem werner_within_error_bar : (pm 2.42 0.20).mem (2 * Real.sqrt 2 * 0.89) := by
  obtain ⟨a, b⟩ := sqrt2_bounds
  constructor
  · show (2.42 : ℝ) - 0.20 ≤ 2 * Real.sqrt 2 * 0.89; nlinarith
  · show 2 * Real.sqrt 2 * 0.89 ≤ (2.42 : ℝ) + 0.20; nlinarith

end WikiPhysics.QuantumNonlocality
