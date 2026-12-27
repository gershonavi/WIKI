import WikiPhysics.Basic

/-!
# Lagrangian (field theory) (לגרנז'יאן (תורת השדות))

Checks of the derivations and worked numbers in the article.

No experimental axiom: the article is about the formalism; its numbers (a string, the pion
Compton wavelength as a range) illustrate derivations and are not tests against a measurement.

* `spring_to_field`: k (q_{i+1} − q_i)² = (k a) · a · ((q_{i+1} − q_i)/a)², so the chain energy
  becomes a·(Y/2)(∂φ/∂x)² per cell with Y = k a, and `string_speed`: √(T/μ) = 100 m/s for
  T = 100 N, μ = 0.01 kg/m.
* `kg_dispersion`: a plane wave with second derivatives −ω²φ (time) and −k²φ (space) solves
  □φ + m²φ = 0 exactly when ω² = k² + m² (φ ≠ 0).
* `kg_energy_average`: with ⟨sin²⟩ = ⟨cos²⟩ = 1/2 the averaged energy density
  ½A²(ω²⟨sin²⟩ + k²⟨sin²⟩ + m²⟨cos²⟩) equals ½A²ω² when ω² = k² + m².
* `string_energy_conservation`: for μ φ_tt = Y φ_xx, ∂_t(½μφ_t² + ½Yφ_x²) + ∂_x(−Yφ_tφ_x) = 0
  (as an identity in the partial derivatives, with φ_xt = φ_tx).
* `poisson_from_EL`: the Euler–Lagrange equation of −(1/8πG)|∇Φ|² − ρΦ,
  −(1/4πG)∇²Φ + ρ = 0, is ∇²Φ = 4πGρ.
* `maxwell_EL_term`: ∂𝓛/∂(∂_μA_ν) for −¼F² is −F^{μν} (checked on one component:
  derivative of −¼·2(a − b)² with respect to a is −(a − b)).
* `coupling_dimension`: in d dimensions [φ] = (d − 2)/2 and the coupling of φⁿ has mass dimension
  d − n(d − 2)/2: zero for φ⁴ in d = 4 and φ³ in d = 6, negative for φ⁶ in d = 4.
* `yukawa_range`: ħc/(m_π c²) = 197.327/139.57 fm ∈ (1.4138, 1.4139) fm.
-/

namespace WikiPhysics.LagrangianFieldTheory

noncomputable section

theorem spring_to_field (k a dq : ℝ) (ha : a ≠ 0) :
    k * dq ^ 2 = (k * a) * a * (dq / a) ^ 2 := by
  first | (field_simp; ring) | field_simp

theorem string_speed : Real.sqrt (100 / 0.01) = (100 : ℝ) := by
  rw [show (100 : ℝ) / 0.01 = 100 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem kg_dispersion (ω k m φ : ℝ) (hφ : φ ≠ 0) :
    (-(ω ^ 2) * φ) - (-(k ^ 2) * φ) + m ^ 2 * φ = 0 ↔ ω ^ 2 = k ^ 2 + m ^ 2 := by
  constructor
  · intro h
    have : (k ^ 2 + m ^ 2 - ω ^ 2) * φ = 0 := by linarith
    rcases mul_eq_zero.mp this with h1 | h1
    · linarith
    · exact absurd h1 hφ
  · intro h; rw [h]; ring

theorem kg_energy_average (A ω k m : ℝ) (h : ω ^ 2 = k ^ 2 + m ^ 2) :
    1 / 2 * A ^ 2 * (ω ^ 2 * (1 / 2) + k ^ 2 * (1 / 2) + m ^ 2 * (1 / 2)) = 1 / 2 * A ^ 2 * ω ^ 2 := by
  rw [h]; ring

theorem string_energy_conservation (μ Y φt φx φtt φxx φxt : ℝ) (hw : μ * φtt = Y * φxx) :
    (μ * φt * φtt + Y * φx * φxt) + (-(Y * φxt * φx) - Y * φt * φxx) = 0 := by
  have : (μ * φt * φtt + Y * φx * φxt) + (-(Y * φxt * φx) - Y * φt * φxx)
      = φt * (μ * φtt - Y * φxx) := by ring
  rw [this, hw]; ring

theorem poisson_from_EL (G lap ρ : ℝ) (hG : G ≠ 0) (hp : Real.pi ≠ 0)
    (h : -(1 / (4 * Real.pi * G)) * lap + ρ = 0) : lap = 4 * Real.pi * G * ρ := by
  have h2 : (1 / (4 * Real.pi * G)) * lap = ρ := by linarith
  rw [one_div, inv_mul_eq_iff_eq_mul₀ (by simp [hG, hp] : (4 * Real.pi * G) ≠ 0)] at h2
  exact h2

theorem maxwell_EL_term (a b : ℝ) :
    HasDerivAt (fun x : ℝ => -(1 / 4) * (2 * (x - b) ^ 2)) (-(a - b)) a := by
  have h1 : HasDerivAt (fun x : ℝ => x - b) 1 a := (hasDerivAt_id a).sub_const b
  have h2 := (h1.pow 2).const_mul (2 : ℝ)
  have h3 := h2.const_mul (-(1 / 4) : ℝ)
  exact h3.congr_deriv (by first | ring | (norm_num; ring) | norm_num | simp)

/-- Mass dimension of the coupling of φⁿ in d dimensions (times 2, to stay in ℤ). -/
def twiceCouplingDim (d n : ℤ) : ℤ := 2 * d - n * (d - 2)

theorem coupling_dimension :
    twiceCouplingDim 4 4 = 0 ∧ twiceCouplingDim 6 3 = 0 ∧ twiceCouplingDim 4 6 < 0 ∧
    twiceCouplingDim 4 3 > 0 := by
  unfold twiceCouplingDim; norm_num

theorem yukawa_range : (1.4138 : ℝ) < 197.327 / 139.57 ∧ (197.327 : ℝ) / 139.57 < 1.4139 := by
  constructor <;> norm_num

end

end WikiPhysics.LagrangianFieldTheory
