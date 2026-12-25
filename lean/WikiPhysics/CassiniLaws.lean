import WikiPhysics.Basic

/-!
# Cassini's laws (חוקי קסיני)

**No experimental axiom.** The lunar angles (spin-axis inclination `I ≈ 1.5424°` to the
ecliptic, mean orbital inclination `i ≈ 5.145°`) and the physical libration parameter
`(C−A)/C ≈ 6.31·10⁻⁴` are quoted inputs. The simplified Cassini-state model of the article
(averaged torque, neglecting `B − A`) gives `I ≈ 1.56°`; we do **not** claim agreement with
the measured value within an error bar, and that numerical root is not proved here.

Exact checks:
* `stationarity_component`: in the frame that precesses with the orbit, with the ecliptic
  pole `K = (0,1)`, the orbit normal `k = (sin i, cos i)` and the spin axis
  `s = (−sin u, cos u)` (`u = ε − i`, opposite side of `K`, Cassini state 2), the
  out-of-plane component of `α (s·k)(s×k) − g (K×s)` equals
  `α cos ε sin ε + g sin(ε − i)` — so the Cassini states are its zeros, and every
  solution has `K, k, s` coplanar (third law);
* `obliquity_sum`: in state 2 the obliquity to the orbit is `I + i = 6.6874°`;
* `nodal_ratio`: `|g|/n = 27.321661/(18.5996·365.25) ∈ (0.004021, 0.004022)`;
* `precession_ratio`: `α/|g| = 1.5·6.31·10⁻⁴/(|g|/n) ∈ (0.235, 0.236)` (simplified α).
-/

namespace WikiPhysics.CassiniLaws

theorem stationarity_component (α g u i : ℝ) :
    α * ((-Real.sin u) * Real.sin i + Real.cos u * Real.cos i) *
        (Real.cos u * Real.sin i - (-Real.sin u) * Real.cos i)
      - g * (1 * (-Real.sin u) - 0 * Real.cos u)
      = α * Real.cos (u + i) * Real.sin (u + i) + g * Real.sin u := by
  rw [Real.cos_add, Real.sin_add]; ring

theorem obliquity_sum : (1.5424:ℝ) + 5.145 = 6.6874 := by norm_num

theorem nodal_ratio :
    (0.004021:ℝ) < 27.321661 / (18.5996 * 365.25) ∧ 27.321661 / (18.5996 * (365.25:ℝ)) < 0.004022 := by
  constructor <;> norm_num

theorem precession_ratio :
    (0.235:ℝ) < 1.5 * 6.31e-4 / (27.321661 / (18.5996 * 365.25)) ∧
      1.5 * (6.31e-4:ℝ) / (27.321661 / (18.5996 * 365.25)) < 0.236 := by
  constructor <;> norm_num

end WikiPhysics.CassiniLaws
