import Mathlib

/-!
# Flavour (particle physics) — טעם (פיזיקה)

* `gmn_quarks`: Q = I₃ + (B + S + C + B′ + T)/2 for each of the six quarks. `gmn_additive`: the rule is linear,
  so it holds for every hadron; `gmn_hadrons` checks p, Λ, K⁺ and Ω⁻.
* Measured (axioms, PDG 2024 direct determinations with their published uncertainties): |V_ud|, |V_us|, |V_ub|.
* `first_row_sum`: from the three bars the sum of squares lies between 0.9972 and 0.9995 when all errors are
  added linearly; so, at one-sigma bars, it is below 1 (`unitarity_outside_error_bar`). This is the known
  2.3σ tension; one-sigma bars do not establish a violation.
* `suppression`: |V_us/V_ud|² is between 0.0525 and 0.0536.
* `ckm_parameters`: n² − (2n − 1) = (n − 1)², split into n(n−1)/2 angles and (n−1)(n−2)/2 phases.
* `muon_decay`: the lepton counters balance. `yukawa_top`: √2·172.6/246 is between 0.99 and 1.
-/

namespace WikiPhysics.FlavourPhysics

/-- Quantum numbers: isospin projection, baryon number, sum of S, C, B′, T. -/
structure Numbers where
  I3 : ℚ
  B : ℚ
  F : ℚ

def charge (n : Numbers) : ℚ := n.I3 + (n.B + n.F) / 2

def add (m n : Numbers) : Numbers := ⟨m.I3 + n.I3, m.B + n.B, m.F + n.F⟩
def anti (n : Numbers) : Numbers := ⟨-n.I3, -n.B, -n.F⟩

def u : Numbers := ⟨1 / 2, 1 / 3, 0⟩
def d : Numbers := ⟨-1 / 2, 1 / 3, 0⟩
def s : Numbers := ⟨0, 1 / 3, -1⟩
def c : Numbers := ⟨0, 1 / 3, 1⟩
def b : Numbers := ⟨0, 1 / 3, -1⟩
def t : Numbers := ⟨0, 1 / 3, 1⟩

theorem gmn_quarks : charge u = 2 / 3 ∧ charge d = -1 / 3 ∧ charge s = -1 / 3 ∧
    charge c = 2 / 3 ∧ charge b = -1 / 3 ∧ charge t = 2 / 3 := by
  unfold charge u d s c b t
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

theorem gmn_additive (m n : Numbers) : charge (add m n) = charge m + charge n ∧
    charge (anti n) = -charge n := by
  unfold charge add anti
  constructor <;> ring

theorem gmn_hadrons : charge (add (add u u) d) = 1 ∧ charge (add (add u d) s) = 0 ∧
    charge (add u (anti s)) = 1 ∧ charge (add (add s s) s) = -1 := by
  unfold charge add anti u d s
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

noncomputable section

axiom Vud : ℝ
axiom Vud_bar : 0.97367 - 0.00032 ≤ Vud ∧ Vud ≤ 0.97367 + 0.00032
axiom Vus : ℝ
axiom Vus_bar : 0.22431 - 0.00085 ≤ Vus ∧ Vus ≤ 0.22431 + 0.00085
axiom Vub : ℝ
axiom Vub_bar : 0.00382 - 0.00020 ≤ Vub ∧ Vub ≤ 0.00382 + 0.00020

lemma sq_bounds (x lo hi : ℝ) (h0 : 0 ≤ lo) (h1 : lo ≤ x) (h2 : x ≤ hi) :
    lo ^ 2 ≤ x ^ 2 ∧ x ^ 2 ≤ hi ^ 2 := by
  constructor <;> nlinarith

theorem first_row_sum : 0.9972 < Vud ^ 2 + Vus ^ 2 + Vub ^ 2 ∧ Vud ^ 2 + Vus ^ 2 + Vub ^ 2 < 0.9995 := by
  have a := sq_bounds Vud _ _ (by norm_num) Vud_bar.1 Vud_bar.2
  have b := sq_bounds Vus _ _ (by norm_num) Vus_bar.1 Vus_bar.2
  have c := sq_bounds Vub _ _ (by norm_num) Vub_bar.1 Vub_bar.2
  constructor
  · have : (0.9972 : ℝ) < (0.97367 - 0.00032) ^ 2 + (0.22431 - 0.00085) ^ 2 + (0.00382 - 0.00020) ^ 2 := by
      norm_num
    linarith [a.1, b.1, c.1]
  · have : (0.97367 + 0.00032) ^ 2 + (0.22431 + 0.00085) ^ 2 + (0.00382 + 0.00020) ^ 2 < (0.9995 : ℝ) := by
      norm_num
    linarith [a.2, b.2, c.2]

theorem unitarity_outside_error_bar : Vud ^ 2 + Vus ^ 2 + Vub ^ 2 ≠ 1 := by
  have := first_row_sum.2
  intro h; linarith

theorem suppression : (0.0525 : ℝ) < (0.22431 / 0.97367) ^ 2 ∧ (0.22431 / 0.97367) ^ 2 < (0.0536 : ℝ) := by
  constructor <;> norm_num

theorem ckm_parameters (n : ℚ) : n ^ 2 - (2 * n - 1) = (n - 1) ^ 2 ∧
    n * (n - 1) / 2 + (n - 1) * (n - 2) / 2 = (n - 1) ^ 2 := by
  constructor <;> ring

theorem phases : ((2 : ℚ) - 1) * (2 - 2) / 2 = 0 ∧ ((3 : ℚ) - 1) * (3 - 2) / 2 = 1 := by
  constructor <;> norm_num

theorem muon_decay : (1 : ℤ) = 0 + 0 + 1 ∧ (0 : ℤ) = 1 + (-1) + 0 := by
  constructor <;> norm_num

theorem yukawa_top : 0.99 < Real.sqrt 2 * 172.6 / 246 ∧ Real.sqrt 2 * 172.6 / 246 < 1 := by
  have s1 : (1.4142 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have s2 : Real.sqrt 2 < 1.4143 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> linarith

end

end WikiPhysics.FlavourPhysics
