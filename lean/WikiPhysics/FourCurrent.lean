import WikiPhysics.Basic

/-!
# Four-current (ארבע-זרם)

Exact statements:
* `invariant`: `(cρ)² - J²` is unchanged by a Lorentz boost; `boost_moving_cloud`, `cloud`: the worked cloud at 0.6 c;
* `no_current_observer`, `no_charge_observer`: the timelike and spacelike cases;
* `pulse`: the continuity equation for a rigidly moving pulse;
* `antisymmetric_sum`: contracting a symmetric with an antisymmetric 4×4 array gives zero, so the field equations force conservation;
* `gauss_component`: μ₀c² = 1/ε₀ turns the 0-component into Gauss's law;
* `wire`: electric field of the wire in the moving frame = v B; `lhc_beam`: the beam numbers; `comoving`: a³ρ constant.

No experimental axiom: the article derives transformation rules from charge invariance, whose experimental test is an axiom
in `ChargeInvariance.lean`. The beam current 0.58 A and the ring length 26659 m are LHC design values, from memory.
Not checked: the delta-function current, the Dirac current, the weak-current history.
-/

namespace WikiPhysics.FourCurrent

noncomputable section

/-- `r = cρ`, `b = v/c`, `g² (1 - b²) = 1` -/
theorem invariant (r J b g : ℝ) (h : g ^ 2 * (1 - b ^ 2) = 1) :
    (g * (r - b * J)) ^ 2 - (g * (J - b * r)) ^ 2 = r ^ 2 - J ^ 2 := by
  linear_combination (r ^ 2 - J ^ 2) * h

theorem cloud : (1.25 : ℝ) ^ 2 * (1 - 0.6 ^ 2) = 1 ∧ (1.25 : ℝ) ^ 2 - 0.75 ^ 2 = 1 ∧ (1.25 : ℝ) * 0.6 = 0.75 ∧
    (224.8 : ℝ) < 0.75 * 299792458 * 1e-6 ∧ (0.75 : ℝ) * 299792458 * 1e-6 < 224.9 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- timelike: the observer with `b = J/r` sees no current -/
theorem no_current_observer (r J g : ℝ) (hr : r ≠ 0) : g * (J - J / r * r) = 0 := by
  rw [div_mul_cancel₀ _ hr]; ring

/-- spacelike: the observer with `b = r/J` sees no charge -/
theorem no_charge_observer (r J g : ℝ) (hJ : J ≠ 0) : g * (r - r / J * J) = 0 := by
  rw [div_mul_cancel₀ _ hJ]; ring

theorem pulse (f : ℝ → ℝ) (f' u x t : ℝ) (h : HasDerivAt f f' (x - u * t)) :
    HasDerivAt (fun t => f (x - u * t)) (-u * f') t ∧ HasDerivAt (fun x => u * f (x - u * t)) (u * f') x ∧
    -u * f' + u * f' = 0 := by
  refine ⟨?_, ?_, by ring⟩
  · have h1 : HasDerivAt (fun t : ℝ => x - u * t) (-u) t := by
      simpa using ((hasDerivAt_id t).const_mul u).const_sub x
    have h2 := h.comp t h1
    convert h2 using 1; ring
  · have h1 : HasDerivAt (fun x : ℝ => x - u * t) 1 x := by
      simpa using (hasDerivAt_id x).sub_const (u * t)
    have h2 := (h.comp x h1).const_mul u
    convert h2 using 1; ring

theorem antisymmetric_sum (S F : Fin 4 → Fin 4 → ℝ) (hS : ∀ i j, S i j = S j i) (hF : ∀ i j, F i j = -F j i) :
    ∑ i, ∑ j, S i j * F i j = 0 := by
  have h : ∑ i, ∑ j, S i j * F i j = -∑ i, ∑ j, S i j * F i j := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hS j i, hF j i]; ring
  linarith

theorem gauss_component (c μ ε divE ρ : ℝ) (hc : c ≠ 0) (hε : ε ≠ 0) (hme : μ * ε * c ^ 2 = 1)
    (h : divE / c = μ * (c * ρ)) : divE = ρ / ε := by
  rw [div_eq_iff hc] at h
  rw [eq_div_iff hε, h]
  linear_combination ρ * hme

/-- field of the line charge v I/c² at distance r equals v times the magnetic field μ₀ I/(2π r) -/
theorem wire_general (v I c μ ε r p : ℝ) (hc : c ≠ 0) (hε : ε ≠ 0) (hr : r ≠ 0) (hp : p ≠ 0) (hme : μ * ε * c ^ 2 = 1) :
    v * I / c ^ 2 / (2 * p * ε * r) = v * (μ * I / (2 * p * r)) := by
  have hμ : μ = 1 / (ε * c ^ 2) := by
    rw [eq_div_iff (mul_ne_zero hε (pow_ne_zero 2 hc))]; linear_combination hme
  rw [hμ]
  field_simp

theorem wire : (1.11e-14 : ℝ) < 100 * 10 / 299792458 ^ 2 ∧ (100 : ℝ) * 10 / 299792458 ^ 2 < 1.12e-14 ∧
    (100 : ℝ) * (2e-7 * 10 / 0.01) = 0.02 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

theorem lhc_beam : (1.93e-9 : ℝ) < 0.58 / 299792458 ∧ (0.58 : ℝ) / 299792458 < 1.94e-9 ∧
    (3.2e14 : ℝ) < 0.58 / 299792458 / 1.602176634e-19 * 26659 ∧
    (0.58 : ℝ) / 299792458 / 1.602176634e-19 * 26659 < 3.23e14 ∧
    (2.0e-8 : ℝ) < 1 / 6930 ^ 2 ∧ (1 : ℝ) / 6930 ^ 2 < 2.1e-8 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem comoving (a₁ a₂ ρ₁ ρ₂ : ℝ) (h2 : a₂ ≠ 0) (h : a₁ ^ 3 * ρ₁ = a₂ ^ 3 * ρ₂) : ρ₂ = ρ₁ * (a₁ / a₂) ^ 3 := by
  rw [div_pow, mul_div_assoc', eq_div_iff (pow_ne_zero 3 h2)]
  linear_combination -h

end

end WikiPhysics.FourCurrent
