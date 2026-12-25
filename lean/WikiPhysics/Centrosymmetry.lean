import WikiPhysics.Basic

/-!
# Centrosymmetry (סימטריה מרכזית)

**No experimental axiom.** The article is about symmetry consequences; its examples are exact.
Checks:
* Neumann's principle for a third-rank polar tensor (piezoelectric `d_ijk`, `χ⁽²⁾`): under
  inversion the tensor must equal its negative, so it vanishes;
* a centrosymmetric pair of atoms contributes `e^{iθ} + e^{−iθ} = 2 cos θ` to the structure
  factor, which is real;
* Friedel's law: for real scattering factors `F(−h) = conj F(h)`, hence `|F(h)| = |F(−h)|`
  (shown for a sum of two atoms);
* counting: the 11 centrosymmetric and 21 non-centrosymmetric point groups make 32; the
  centrosymmetric space groups listed by number ranges
  (2, 10–15, 47–74, 83–88, 123–142, 147–148, 162–167, 175–176, 191–194, 200–206, 221–230)
  are 92.
-/

namespace WikiPhysics.Centrosymmetry

open Complex

theorem odd_tensor_vanishes (d : ℝ) (h : d = -d) : d = 0 := by linarith

theorem pair_real (θ : ℝ) :
    Complex.exp (θ * I) + Complex.exp (-(θ * I)) = (2 * Real.cos θ : ℝ) := by
  rw [← Complex.cos_add_sin_I, ← neg_mul, ← Complex.ofReal_neg, ← Complex.cos_add_sin_I]
  push_cast
  rw [Complex.cos_neg, Complex.sin_neg]
  ring

theorem friedel (f1 f2 θ1 θ2 : ℝ) :
    (starRingEnd ℂ) ((f1:ℂ) * Complex.exp (θ1 * I) + f2 * Complex.exp (θ2 * I)) =
      (f1:ℂ) * Complex.exp (-(θ1:ℂ) * I) + f2 * Complex.exp (-(θ2:ℂ) * I) := by
  simp only [map_add, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I,
    Complex.conj_ofReal]
  ring_nf

theorem point_groups : 11 + 21 = 32 := by norm_num

def ranges : List (ℕ × ℕ) :=
  [(2, 2), (10, 15), (47, 74), (83, 88), (123, 142), (147, 148), (162, 167), (175, 176),
   (191, 194), (200, 206), (221, 230)]

theorem centrosymmetric_space_groups : (ranges.map (fun p => p.2 + 1 - p.1)).sum = 92 := by decide

end WikiPhysics.Centrosymmetry
