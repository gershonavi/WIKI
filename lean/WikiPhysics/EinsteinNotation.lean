import WikiPhysics.Basic

/-!
# Einstein notation — מוסכמת הסכימה של איינשטיין

Checks of the index identities and worked examples in the article. All sums over a repeated index
are written out explicitly (three terms for indices in `Fin 3`), which is exactly what the
summation convention abbreviates.

* `eps` is the Levi-Civita symbol on `Fin 3`, `delta` the Kronecker delta (integer valued).
* `delta_trace`: δᵢᵢ = 3. `eps_antisymm`: ε is antisymmetric in its first two indices.
* `eps_delta`: εᵢⱼₖ εᵢₘₙ = δⱼₘ δₖₙ − δⱼₙ δₖₘ for all j, k, m, n (checked case by case, 81 cases).
* `eps_delta_one`: εᵢⱼₖ εᵢⱼₙ = 2 δₖₙ; `eps_full`: εᵢⱼₖ εᵢⱼₖ = 6.
* `cross_example`: for u = (1, 2, 3), v = (4, 5, 6), (u × v)ᵢ = εᵢⱼₖ uⱼ vₖ = (−3, 6, −3);
  `dot_example`: uᵢ vᵢ = 32; `cross_orthogonal`: (u × v)ᵢ uᵢ = 0.
* `matmul_example`: Cᵢₖ = Aᵢⱼ Bⱼₖ for A = (1 2; 3 4), B = (5 6; 7 8) gives (19 22; 43 50);
  `trace_example`: Cᵢᵢ = 69; `frobenius_example`: Aᵢⱼ Aᵢⱼ = 30.
* `covector_invariant`: w(v) = wᵢ vⁱ = 11 in the basis (e₁, e₂) and in the basis (2e₁, e₁ + e₂),
  where v has components (3, 2) and (1/2, 2), w has components (1, 4) and (2, 5).
* `minkowski_example`: with η = diag(1, −1, −1, −1) and x^μ = (5, 3, 0, 0), x_μ = (5, −3, 0, 0) and
  x^μ x_μ = 16.

No experimental axiom: the article is about notation; there is no measured quantity.
-/

namespace WikiPhysics.EinsteinNotation

set_option maxRecDepth 20000

/-- Levi-Civita symbol on `Fin 3` (indices 0, 1, 2 stand for 1, 2, 3). -/
def eps (i j k : Fin 3) : ℤ :=
  if (i, j, k) = (0, 1, 2) ∨ (i, j, k) = (1, 2, 0) ∨ (i, j, k) = (2, 0, 1) then 1
  else if (i, j, k) = (0, 2, 1) ∨ (i, j, k) = (2, 1, 0) ∨ (i, j, k) = (1, 0, 2) then -1
  else 0

def delta (i j : Fin 3) : ℤ := if i = j then 1 else 0

theorem delta_trace : delta 0 0 + delta 1 1 + delta 2 2 = 3 := by decide

theorem eps_antisymm : ∀ i j k : Fin 3, eps i j k = - eps j i k := by
  first
  | decide
  | (intro i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl)

theorem eps_delta : ∀ j k m n : Fin 3,
    eps 0 j k * eps 0 m n + eps 1 j k * eps 1 m n + eps 2 j k * eps 2 m n =
      delta j m * delta k n - delta j n * delta k m := by
  first
  | decide
  | (intro j k m n; fin_cases j <;> fin_cases k <;> fin_cases m <;> fin_cases n <;> rfl)

theorem eps_delta_one : ∀ k n : Fin 3,
    (eps 0 0 k * eps 0 0 n + eps 1 0 k * eps 1 0 n + eps 2 0 k * eps 2 0 n) +
    (eps 0 1 k * eps 0 1 n + eps 1 1 k * eps 1 1 n + eps 2 1 k * eps 2 1 n) +
    (eps 0 2 k * eps 0 2 n + eps 1 2 k * eps 1 2 n + eps 2 2 k * eps 2 2 n) = 2 * delta k n := by
  decide

/-- εᵢⱼₖ εᵢⱼₖ = 6: contract the previous identity over k = n. -/
theorem eps_full :
    (2 * delta 0 0 + 2 * delta 1 1 + 2 * delta 2 2 : ℤ) = 6 := by decide

def u : Fin 3 → ℤ := ![1, 2, 3]
def v : Fin 3 → ℤ := ![4, 5, 6]

/-- (a × b)ᵢ = εᵢⱼₖ aⱼ bₖ, the nine terms over j, k written out. -/
def cross (a b : Fin 3 → ℤ) (i : Fin 3) : ℤ :=
  eps i 0 0 * a 0 * b 0 + eps i 0 1 * a 0 * b 1 + eps i 0 2 * a 0 * b 2 +
  eps i 1 0 * a 1 * b 0 + eps i 1 1 * a 1 * b 1 + eps i 1 2 * a 1 * b 2 +
  eps i 2 0 * a 2 * b 0 + eps i 2 1 * a 2 * b 1 + eps i 2 2 * a 2 * b 2

def dot (a b : Fin 3 → ℤ) : ℤ := a 0 * b 0 + a 1 * b 1 + a 2 * b 2

theorem cross_example : cross u v 0 = -3 ∧ cross u v 1 = 6 ∧ cross u v 2 = -3 := by decide

theorem dot_example : dot u v = 32 := by decide

theorem cross_orthogonal : dot (cross u v) u = 0 ∧ dot (cross u v) v = 0 := by decide

def A : Fin 2 → Fin 2 → ℤ := ![![1, 2], ![3, 4]]
def B : Fin 2 → Fin 2 → ℤ := ![![5, 6], ![7, 8]]
def C (i k : Fin 2) : ℤ := A i 0 * B 0 k + A i 1 * B 1 k

theorem matmul_example : C 0 0 = 19 ∧ C 0 1 = 22 ∧ C 1 0 = 43 ∧ C 1 1 = 50 := by decide

theorem trace_example : C 0 0 + C 1 1 = 69 := by decide

theorem frobenius_example :
    A 0 0 * A 0 0 + A 0 1 * A 0 1 + A 1 0 * A 1 0 + A 1 1 * A 1 1 = 30 := by decide

theorem covector_invariant :
    (1 : ℚ) * 3 + 4 * 2 = 11 ∧ (2 : ℚ) * (1 / 2) + 5 * 2 = 11 ∧
    -- the new components describe the same vector: (1/2)(2e₁) + 2(e₁ + e₂) = 3e₁ + 2e₂
    (1 / 2 : ℚ) * 2 + 2 * 1 = 3 ∧ (1 / 2 : ℚ) * 0 + 2 * 1 = 2 ∧
    -- and the same covector: w(2e₁) = 2·1, w(e₁ + e₂) = 1 + 4
    (2 : ℚ) * 1 = 2 ∧ (1 : ℚ) + 4 = 5 := by
  norm_num

def eta (μ ν : Fin 4) : ℤ := if μ = ν then (if μ = 0 then 1 else -1) else 0
def xup : Fin 4 → ℤ := ![5, 3, 0, 0]
def xdown (μ : Fin 4) : ℤ := eta μ 0 * xup 0 + eta μ 1 * xup 1 + eta μ 2 * xup 2 + eta μ 3 * xup 3

theorem minkowski_example :
    xdown 0 = 5 ∧ xdown 1 = -3 ∧ xdown 2 = 0 ∧ xdown 3 = 0 ∧
    xup 0 * xdown 0 + xup 1 * xdown 1 + xup 2 * xdown 2 + xup 3 * xdown 3 = 16 := by decide

end WikiPhysics.EinsteinNotation
