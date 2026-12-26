import WikiPhysics.Basic

/-!
# T-symmetry — סימטריית T

Exact checks of the derivations in the article:
* `reversed_trajectory`: if `x' = v` and `v' = F(x)/m` for all `t`, then `y(t) = x(−t)`,
  `w(t) = −v(−t)` satisfy `y' = w` and `w' = F(y)/m`: Newton's law with position-dependent
  forces is invariant under time reversal;
* `friction_not_invariant`: with a friction term the reversed motion obeys `m ẍ = F + b ẋ`
  instead of `F − b ẋ` (sign flip of the odd term);
* `lorentz_force_invariant`: `(−v) × (−B) = v × B`, componentwise;
* `spin_half_T_squared`: the real matrix `(0 −1; 1 0)` that represents `T = −iσ_y K` on spin ½
  squares to `−1` (so `T² = −1`, the origin of Kramers degeneracy);
* `kramers_orthogonal`: if an antiunitary `T` satisfies `⟨Tφ, Tψ⟩ = ⟨ψ, φ⟩` and `T²ψ = −ψ`, then
  `⟨ψ, Tψ⟩ = 0` (stated for the complex number `z = ⟨ψ, Tψ⟩`: `z = −z` forces `z = 0`);
* numbers: `all_left_probability` (2⁻¹⁰⁰ < 10⁻³⁰), `edm_frequency`
  (2dE/h for d = 1.8·10⁻²⁶ e cm, E = 10 kV/cm lies in (8.6, 8.8)·10⁻⁸ Hz).

**Experimental axiom (published bar).** The neutron electric dipole moment,
`|d_n| ≤ 1.8·10⁻²⁶ e·cm` (90% C.L., Abel et al., PRL 124, 081803 (2020)).
`theta_bound`: with the order-of-magnitude model `d_n = 10⁻¹⁶ θ e·cm` (our coefficient; the
literature values range over a factor of a few), `|θ| ≤ 1.8·10⁻¹⁰`.
-/

namespace WikiPhysics.TSymmetry

theorem reversed_trajectory (x v F : ℝ → ℝ) (m : ℝ)
    (hx : ∀ t, HasDerivAt x (v t) t) (hv : ∀ t, HasDerivAt v (F (x t) / m) t) (t : ℝ) :
    HasDerivAt (fun s => x (-s)) (-v (-t)) t ∧
    HasDerivAt (fun s => -v (-s)) (F (x (-t)) / m) t := by
  constructor
  · have h := (hx (-t)).comp t (hasDerivAt_neg t)
    convert h using 1
    ring
  · have h := ((hv (-t)).comp t (hasDerivAt_neg t)).neg
    convert h using 1
    ring

theorem friction_not_invariant (m a v F b : ℝ) (h : m * a = F - b * v) :
    m * a = F + b * (-v) := by linarith

theorem lorentz_force_invariant (v1 v2 v3 B1 B2 B3 : ℝ) :
    ((-v2) * (-B3) - (-v3) * (-B2), (-v3) * (-B1) - (-v1) * (-B3), (-v1) * (-B2) - (-v2) * (-B1)) =
    (v2 * B3 - v3 * B2, v3 * B1 - v1 * B3, v1 * B2 - v2 * B1) := by
  simp only [neg_mul_neg]

/-- 2×2 integer matrices `(a b; c d)`. -/
structure M2 where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
deriving DecidableEq

def M2.mul (p q : M2) : M2 :=
  ⟨p.a * q.a + p.b * q.c, p.a * q.b + p.b * q.d, p.c * q.a + p.d * q.c, p.c * q.b + p.d * q.d⟩

theorem spin_half_T_squared :
    (⟨0, -1, 1, 0⟩ : M2).mul ⟨0, -1, 1, 0⟩ = ⟨-1, 0, 0, -1⟩ := by decide

theorem kramers_orthogonal (z : ℂ) (h : z = -z) : z = 0 := by
  have : 2 * z = 0 := by linear_combination h
  simpa using this

theorem all_left_probability : (1 / 2 : ℝ) ^ 100 < 1e-30 := by norm_num

theorem edm_frequency : (8.6e-8 : ℝ) < 2 * (1.8e-28 * e) * 1e6 / h ∧ 2 * (1.8e-28 * e) * 1e6 / h < 8.8e-8 := by
  unfold e h
  norm_num

/-- Neutron electric dipole moment in units of e·cm. -/
axiom d_n : ℝ
/-- Abel et al. (2020): |d_n| < 1.8·10⁻²⁶ e·cm at 90% C.L. -/
axiom d_n_bar : -1.8e-26 ≤ d_n ∧ d_n ≤ (1.8e-26 : ℝ)

theorem theta_bound (θ : ℝ) (hmodel : d_n = 1e-16 * θ) : |θ| ≤ 1.8e-10 := by
  obtain ⟨h1, h2⟩ := d_n_bar
  rw [abs_le]
  constructor <;> nlinarith

end WikiPhysics.TSymmetry
