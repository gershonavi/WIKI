import WikiPhysics.Basic

/-!
# Potential vorticity (ערבוליות פוטנציאלית)

* `shallow_water`: if `(ζ+f)' = −(ζ+f) D` and `h' = −h D` along the motion, then `((ζ+f)/h)' = 0`;
* `ridge`: the ridge example, `ζ = −0.2 f`; `standing_wave`: `y = A sin(kx)` with `U k² = β` solves `U y'' = −β y`;
* `layer`: Ertel's form between two θ surfaces equals `(δθ/ρ)(ζ+f)/h`.
Numbers: the wavelength 6050 km (squared), PV of troposphere and stratosphere, the Rossby radius, f at latitude 45°.

No experimental axiom: the densities and stabilities are round typical values of the atmosphere, not measurements.
Not checked: the derivation of the vorticity equation, Ertel's theorem in general, inversion.
-/

namespace WikiPhysics.PotentialVorticity

noncomputable section

open Real

theorem shallow_water (Z h : ℝ → ℝ) (D t : ℝ) (h0 : h t ≠ 0)
    (hZ : HasDerivAt Z (-(Z t * D)) t) (hh : HasDerivAt h (-(h t * D)) t) :
    HasDerivAt (fun s => Z s / h s) 0 t := by
  convert hZ.div hh h0 using 1
  field_simp
  ring

theorem ridge (f z : ℝ) (h : (z + f) / 8 = f / 10) : z = -(0.2 * f) := by linarith

theorem standing_wave (A k U β x : ℝ) (h : U * k ^ 2 = β) :
    HasDerivAt (fun x => A * sin (k * x)) (A * k * cos (k * x)) x ∧
    HasDerivAt (fun x => A * k * cos (k * x)) (-(A * k ^ 2 * sin (k * x))) x ∧
    U * (-(A * k ^ 2 * sin (k * x))) = -β * (A * sin (k * x)) := by
  have h1 : HasDerivAt (fun x : ℝ => k * x) k x := by simpa using (hasDerivAt_id x).const_mul k
  refine ⟨?_, ?_, ?_⟩
  · convert h1.sin.const_mul A using 1; ring
  · convert h1.cos.const_mul (A * k) using 1; ring
  · rw [← h]; ring

theorem layer (ρ dθ h w : ℝ) (hρ : ρ ≠ 0) (hh : h ≠ 0) : 1 / ρ * (w * (dθ / h)) = dθ / ρ * (w / h) := by
  field_simp

/-- `L² = 4π² U/β`, metres squared -/
theorem wavelength : (6.03e6 : ℝ) ^ 2 < 4 * π ^ 2 * (15 / 1.62e-11) ∧ 4 * π ^ 2 * (15 / 1.62e-11) < (6.06e6 : ℝ) ^ 2 := by
  have a := Real.pi_gt_d4
  have b := Real.pi_lt_d4
  have s1 : (9.869 : ℝ) < π ^ 2 := by nlinarith
  have s2 : π ^ 2 < (9.870 : ℝ) := by nlinarith
  constructor
  · have : (6.03e6 : ℝ) ^ 2 < 4 * 9.869 * (15 / 1.62e-11) := by norm_num
    nlinarith
  · have : 4 * 9.870 * (15 / 1.62e-11) < (6.06e6 : ℝ) ^ 2 := by norm_num
    nlinarith

/-- `sin 45° = √2/2`; f = 2Ω sin φ -/
theorem coriolis : (1.031e-4 : ℝ) < 2 * 7.292e-5 * (√2 / 2) ∧ 2 * 7.292e-5 * (√2 / 2) < (1.032e-4 : ℝ) := by
  have a : (1.414 : ℝ) < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have b : √2 < (1.4143 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> linarith

theorem pv_values : (0.47 : ℝ) < 1e-4 * 0.0035 / 0.74 * 1e6 ∧ 1e-4 * 0.0035 / 0.74 * 1e6 < (0.48 : ℝ) ∧
    (4.8 : ℝ) < 1e-4 * 0.015 / 0.31 * 1e6 ∧ 1e-4 * 0.015 / 0.31 * 1e6 < (4.9 : ℝ) := by norm_num

theorem sverdrup : (1e-7 / (1000 * 2e-11) : ℝ) = 5 ∧ (5 * 5e6 : ℝ) = 2.5e7 := by norm_num

theorem rossby_radius : (0.01 * 10000 / 1e-4 : ℝ) = 1000000 := by norm_num

end

end WikiPhysics.PotentialVorticity
