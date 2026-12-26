import WikiPhysics.Basic

/-!
# Dirac quantization condition (תנאי הקוונטיזציה של דיראק)

**No experimental axiom**: no magnetic monopole has been observed; the
condition and its numerical consequences are checked. (`h`, `e` are exact SI
constants; `α` is the CODATA 2018 value, used as input.)

* `string_invisible`: `exp(i·2πn) = 1`, so `qg = nh` makes the Dirac string's
  Aharonov–Bohm phase trivial;
* `angular_momentum`: `qg/(4π) = n ħ/2` ⟺ `qg = n·2πħ`;
* `dirac_flux`: `h/e ∈ (4.1356e-15, 4.1357e-15)` Wb, twice `h/2e`;
* `magnetic_coupling`: `1/(4α) ∈ (34.25, 34.27)`;
* `energy_in_field`: `(h/e)·1·1/(4π·1e-7)/1.602176634e-10 ∈ (20.5, 20.6)` GeV.
-/

namespace WikiPhysics.DiracQuantization

open Complex

def h : ℝ := 6.62607015e-34
def e : ℝ := 1.602176634e-19

theorem string_invisible (n : ℤ) : Complex.exp (2 * Real.pi * I * n) = 1 := by
  rw [show (2 * Real.pi * I * n : ℂ) = n * (2 * Real.pi * I) by ring]
  exact Complex.exp_int_mul_two_pi_mul_I n

theorem angular_momentum (q g ħ : ℝ) (n : ℤ) :
    q * g / (4 * Real.pi) = n * ħ / 2 ↔ q * g = n * (2 * Real.pi * ħ) := by
  have hp : (4 * Real.pi) ≠ 0 := by positivity
  constructor
  · intro H; field_simp at H; linarith
  · intro H; rw [H]; field_simp; ring

theorem dirac_flux : 4.1356e-15 < h / e ∧ h / e < 4.1357e-15 ∧ h / e = 2 * (h / (2 * e)) := by
  unfold h e
  refine ⟨?_, ?_, ?_⟩
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num
  · field_simp

theorem magnetic_coupling :
    (34.25 : ℝ) < 1 / (4 * 7.2973525693e-3) ∧ (1 / (4 * 7.2973525693e-3) : ℝ) < 34.27 := by
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; norm_num
  · rw [div_lt_iff₀ (by norm_num)]; norm_num

theorem energy_in_field :
    20.5 < h / e / (4 * Real.pi * 1e-7) / 1.602176634e-10 ∧
    h / e / (4 * Real.pi * 1e-7) / 1.602176634e-10 < 20.6 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hp : 0 < Real.pi := Real.pi_pos
  have e1 : h / e / (4 * Real.pi * 1e-7) / 1.602176634e-10 =
      (h / e / (4 * 1e-7 * 1.602176634e-10)) / Real.pi := by
    field_simp
  have k1 : (64.53 : ℝ) < h / e / (4 * 1e-7 * 1.602176634e-10) := by
    unfold h e; rw [lt_div_iff₀ (by norm_num)]; rw [lt_div_iff₀ (by norm_num)]; norm_num
  have k2 : h / e / (4 * 1e-7 * 1.602176634e-10) < (64.54 : ℝ) := by
    unfold h e; rw [div_lt_iff₀ (by norm_num)]; rw [div_lt_iff₀ (by norm_num)]; norm_num
  rw [e1]
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

end WikiPhysics.DiracQuantization
