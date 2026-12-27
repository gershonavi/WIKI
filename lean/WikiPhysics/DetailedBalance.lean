import WikiPhysics.Basic

/-!
# Detailed balance (איזון מפורט)

Checks of the derivations and worked numbers in the article.

General statements (exact):
* `db_stationary`: for any finite Markov chain whose rows sum to 1, an
  assignment `pi` that satisfies detailed balance `pi i * P i j = pi j * P j i`
  is stationary, `∑ i, pi i * P i j = pi j`.
* `kolmogorov_three`: detailed balance with positive weights implies the
  Kolmogorov loop condition `P₁₂ P₂₃ P₃₁ = P₁₃ P₃₂ P₂₁`.
* `wegscheider`: the same statement in chemical language: rate constants around a
  triangle of reactions satisfy `k_AB k_BC k_CA = k_BA k_CB k_AC`.
* `metropolis_db`, `barker_db`: the Metropolis–Hastings acceptance
  `min(1, v/u)` and the Barker acceptance `b/(a+b)` both satisfy detailed balance.
* `einstein_balance`: detailed balance between absorption, spontaneous and
  stimulated emission, with a Boltzmann ratio `g₁ N₂ = g₂ N₁ y` (`y = e^{-hν/kT}`)
  and `g₁ B₁₂ = g₂ B₂₁`, gives `B₂₁ ρ (1 - y) = A₂₁ y`, and (`planck_form`)
  `ρ = A₂₁ y / (B₂₁ (1 - y))`, Planck's form `(A₂₁/B₂₁)/(e^{x} - 1)`.

Worked numbers:
* the three-state Metropolis chain `P` with `pi = (1/2, 1/3, 1/6)`: the three
  detailed-balance equations, stationarity column by column, the Kolmogorov
  products `1/24 = 1/24`, `det P = 0`, and the left eigenvector `(0, 1/6, -1/6)`
  with eigenvalue `-1/4`;
* the cyclic chain `Q`: uniform distribution stationary, net current `1/9`,
  loop products `1/8` and `1/216` (ratio 27), so it violates the criterion;
  stationary entropy production `3 · (1/9) · log 3 > 0`;
* the Wegscheider example `(1/9, 2/9, 6/9)` and the symmetric Onsager weights;
* `x = (hc/k_B)/(λ T)` for 10 μm at 300 K lies in `(4.79, 4.80)`.

No experimental axiom: detailed balance is a structural principle, and the numbers
in the article are worked examples, not measurements. The value
`hc/k_B = 1.438777e-2 m·K` is exact in the 2019 SI to the digits used (it follows
from the exact `h`, `c`, `k_B`). Not checked here: the eigenvalues of the cyclic
chain (`± i√3/6`), the exponentials `e^x - 1`, and the Monte Carlo histogram.
-/

namespace WikiPhysics.DetailedBalance

noncomputable section

open Finset

/-- Detailed balance implies stationarity, for any finite state space. -/
theorem db_stationary {n : ℕ} (pi : Fin n → ℝ) (P : Fin n → Fin n → ℝ)
    (hdb : ∀ i j, pi i * P i j = pi j * P j i) (hrow : ∀ i, ∑ j, P i j = 1) (j : Fin n) :
    ∑ i, pi i * P i j = pi j := by
  have h1 : ∑ i, pi i * P i j = ∑ i, pi j * P j i :=
    Finset.sum_congr rfl (fun i _ => hdb i j)
  rw [h1, ← Finset.mul_sum, hrow j, mul_one]

/-- Kolmogorov's criterion for a three-cycle follows from detailed balance. -/
theorem kolmogorov_three (pi1 pi2 pi3 P12 P21 P23 P32 P31 P13 : ℝ)
    (h1 : 0 < pi1) (h2 : 0 < pi2) (h3 : 0 < pi3)
    (e12 : pi1 * P12 = pi2 * P21) (e23 : pi2 * P23 = pi3 * P32) (e31 : pi3 * P31 = pi1 * P13) :
    P12 * P23 * P31 = P13 * P32 * P21 := by
  have key : (pi1 * pi2 * pi3) * (P12 * P23 * P31) = (pi1 * pi2 * pi3) * (P13 * P32 * P21) := by
    calc (pi1 * pi2 * pi3) * (P12 * P23 * P31)
        = (pi1 * P12) * (pi2 * P23) * (pi3 * P31) := by ring
      _ = (pi2 * P21) * (pi3 * P32) * (pi1 * P13) := by rw [e12, e23, e31]
      _ = (pi1 * pi2 * pi3) * (P13 * P32 * P21) := by ring
  have hne : pi1 * pi2 * pi3 ≠ 0 := (mul_pos (mul_pos h1 h2) h3).ne'
  exact mul_left_cancel₀ hne key

/-- Wegscheider's condition for a triangle of reactions A ⇌ B ⇌ C ⇌ A. -/
theorem wegscheider (A B C kAB kBA kBC kCB kCA kAC : ℝ)
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (e1 : kAB * A = kBA * B) (e2 : kBC * B = kCB * C) (e3 : kCA * C = kAC * A) :
    kAB * kBC * kCA = kBA * kCB * kAC := by
  have h := kolmogorov_three A B C kAB kBA kBC kCB kCA kAC hA hB hC
    (by linear_combination e1) (by linear_combination e2) (by linear_combination e3)
  linear_combination h

/-- The Metropolis–Hastings acceptance rule satisfies detailed balance:
with `u = pi_i q_ij`, `v = pi_j q_ji`, both fluxes equal `min u v`. -/
theorem metropolis_db (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    u * min 1 (v / u) = v * min 1 (u / v) := by
  rcases le_total u v with h | h
  · rw [min_eq_left ((one_le_div hu).mpr h), min_eq_right ((div_le_one hv).mpr h)]
    field_simp
  · rw [min_eq_right ((div_le_one hu).mpr h), min_eq_left ((one_le_div hv).mpr h)]
    field_simp

/-- The Barker (Glauber) acceptance rule also satisfies detailed balance. -/
theorem barker_db (a b q : ℝ) :
    a * (q * (b / (a + b))) = b * (q * (a / (a + b))) := by
  ring

/-- Einstein's detailed balance for a two-level atom in thermal radiation. -/
theorem einstein_balance (N1 N2 g1 g2 A21 B12 B21 ρ y : ℝ)
    (hN1 : 0 < N1) (hg2 : 0 < g2)
    (hbal : B12 * ρ * N1 = A21 * N2 + B21 * ρ * N2)
    (hboltz : g1 * N2 = g2 * N1 * y)
    (hg : g1 * B12 = g2 * B21) :
    B21 * ρ * (1 - y) = A21 * y := by
  have e : g2 * N1 * (B21 * ρ * (1 - y) - A21 * y) = 0 := by
    linear_combination g1 * hbal - ρ * N1 * hg + (A21 + B21 * ρ) * hboltz
  have hne : g2 * N1 ≠ 0 := (mul_pos hg2 hN1).ne'
  have h0 := (mul_eq_zero.mp e).resolve_left hne
  linear_combination h0

/-- Planck's form of the spectral density, from `einstein_balance`:
`ρ = A₂₁ y / (B₂₁ (1 - y))`, which equals `(A₂₁/B₂₁)/(e^{x} - 1)` for `y = e^{-x}`. -/
theorem planck_form (N1 N2 g1 g2 A21 B12 B21 ρ y : ℝ)
    (hN1 : 0 < N1) (hg2 : 0 < g2) (hB : 0 < B21) (hy1 : y < 1)
    (hbal : B12 * ρ * N1 = A21 * N2 + B21 * ρ * N2)
    (hboltz : g1 * N2 = g2 * N1 * y)
    (hg : g1 * B12 = g2 * B21) :
    ρ = A21 * y / (B21 * (1 - y)) := by
  have h := einstein_balance N1 N2 g1 g2 A21 B12 B21 ρ y hN1 hg2 hbal hboltz hg
  have h2 : 0 < 1 - y := by linarith
  rw [eq_div_iff (mul_pos hB h2).ne']
  linear_combination h

/-! ## The three-state Metropolis chain -/

def pi1 : ℝ := 1 / 2
def pi2 : ℝ := 1 / 3
def pi3 : ℝ := 1 / 6
def P11 : ℝ := 1 / 2
def P12 : ℝ := 1 / 3
def P13 : ℝ := 1 / 6
def P21 : ℝ := 1 / 2
def P22 : ℝ := 1 / 4
def P23 : ℝ := 1 / 4
def P31 : ℝ := 1 / 2
def P32 : ℝ := 1 / 2
def P33 : ℝ := 0

theorem rows_sum :
    P11 + P12 + P13 = 1 ∧ P21 + P22 + P23 = 1 ∧ P31 + P32 + P33 = 1 := by
  unfold P11 P12 P13 P21 P22 P23 P31 P32 P33; norm_num

/-- The entries come from the Metropolis rule with proposal 1/2. -/
theorem entries_metropolis :
    P12 = 1 / 2 * min 1 (pi2 / pi1) ∧ P13 = 1 / 2 * min 1 (pi3 / pi1) ∧
    P21 = 1 / 2 * min 1 (pi1 / pi2) ∧ P23 = 1 / 2 * min 1 (pi3 / pi2) ∧
    P31 = 1 / 2 * min 1 (pi1 / pi3) ∧ P32 = 1 / 2 * min 1 (pi2 / pi3) := by
  unfold P12 P13 P21 P23 P31 P32 pi1 pi2 pi3
  norm_num [min_def]

theorem pairs_balanced :
    pi1 * P12 = pi2 * P21 ∧ pi1 * P13 = pi3 * P31 ∧ pi2 * P23 = pi3 * P32 := by
  unfold pi1 pi2 pi3 P12 P21 P13 P31 P23 P32; norm_num

theorem columns_stationary :
    pi1 * P11 + pi2 * P21 + pi3 * P31 = pi1 ∧
    pi1 * P12 + pi2 * P22 + pi3 * P32 = pi2 ∧
    pi1 * P13 + pi2 * P23 + pi3 * P33 = pi3 := by
  unfold pi1 pi2 pi3 P11 P12 P13 P21 P22 P23 P31 P32 P33; norm_num

theorem kolmogorov_numbers :
    P12 * P23 * P31 = 1 / 24 ∧ P13 * P32 * P21 = 1 / 24 := by
  unfold P12 P23 P31 P13 P32 P21; norm_num

theorem det_zero :
    P11 * (P22 * P33 - P23 * P32) - P12 * (P21 * P33 - P23 * P31)
      + P13 * (P21 * P32 - P22 * P31) = 0 := by
  unfold P11 P12 P13 P21 P22 P23 P31 P32 P33; norm_num

/-- `d = (0, 1/6, -1/6)` is a left eigenvector with eigenvalue `-1/4`. -/
theorem left_eigen :
    (0 : ℝ) * P11 + (1 / 6) * P21 + (-1 / 6) * P31 = (-1 / 4) * 0 ∧
    (0 : ℝ) * P12 + (1 / 6) * P22 + (-1 / 6) * P32 = (-1 / 4) * (1 / 6) ∧
    (0 : ℝ) * P13 + (1 / 6) * P23 + (-1 / 6) * P33 = (-1 / 4) * (-1 / 6) := by
  unfold P11 P12 P13 P21 P22 P23 P31 P32 P33; norm_num

/-- Two steps from state 3: `p(2) = (1/2, 7/24, 5/24)`. -/
theorem two_steps :
    (1 / 2 : ℝ) * P11 + (1 / 2) * P21 = 1 / 2 ∧
    (1 / 2 : ℝ) * P12 + (1 / 2) * P22 = 7 / 24 ∧
    (1 / 2 : ℝ) * P13 + (1 / 2) * P23 = 5 / 24 := by
  unfold P11 P12 P13 P21 P22 P23; norm_num

/-! ## The cyclic chain -/

def qf : ℝ := 1 / 2
def qb : ℝ := 1 / 6
def qs : ℝ := 1 / 3

theorem cyclic_doubly_stochastic : qs + qf + qb = 1 := by unfold qs qf qb; norm_num

theorem cyclic_current : (1 / 3 : ℝ) * qf - (1 / 3) * qb = 1 / 9 := by
  unfold qf qb; norm_num

theorem cyclic_loop_products :
    qf ^ 3 = 1 / 8 ∧ qb ^ 3 = 1 / 216 ∧ qf ^ 3 / qb ^ 3 = 27 ∧ qf ^ 3 ≠ qb ^ 3 := by
  unfold qf qb; norm_num

theorem cyclic_entropy_production_pos : 0 < 3 * (1 / 9 : ℝ) * Real.log 3 := by
  have h : 0 < Real.log 3 := Real.log_pos (by norm_num)
  exact mul_pos (by norm_num) h

theorem cyclic_affinity : 3 * (1 / 9 : ℝ) * Real.log 3 = (1 / 9) * Real.log 27 := by
  have : Real.log 27 = 3 * Real.log 3 := by
    rw [show (27 : ℝ) = 3 ^ 3 by norm_num, Real.log_pow]; norm_num
  rw [this]; ring

/-! ## Wegscheider example and Onsager symmetry -/

theorem wegscheider_example :
    (2 : ℝ) * (1 / 9) = 1 * (2 / 9) ∧ (3 : ℝ) * (2 / 9) = 1 * (6 / 9) ∧
    (1 : ℝ) * (6 / 9) = 6 * (1 / 9) ∧ (1 / 9 : ℝ) + 2 / 9 + 6 / 9 = 1 ∧
    (2 : ℝ) * 3 * 1 = 1 * 1 * 6 := by norm_num

theorem onsager_weights :
    (2 : ℝ) * (1 / 9) = 2 / 9 ∧ (1 : ℝ) * (2 / 9) = 2 / 9 ∧
    (3 : ℝ) * (2 / 9) = 6 / 9 ∧ (1 : ℝ) * (6 / 9) = 6 / 9 ∧
    (6 : ℝ) * (1 / 9) = 6 / 9 := by norm_num

/-! ## Stimulated vs spontaneous emission -/

def c2 : ℝ := 1.438777e-2

theorem x_infrared : 4.79 < c2 / (1e-5 * 300) ∧ c2 / (1e-5 * 300) < 4.80 := by
  unfold c2; constructor <;> norm_num

theorem x_visible : 4.96 < c2 / (5e-7 * 5800) ∧ c2 / (5e-7 * 5800) < 4.97 := by
  unfold c2; constructor <;> norm_num

end

end WikiPhysics.DetailedBalance
