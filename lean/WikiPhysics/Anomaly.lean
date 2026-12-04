import WikiPhysics.Basic

/-!
# אנומליה (פיזיקה) (Anomaly)

* Gauge-anomaly cancellation in one generation of the Standard Model (hypercharge `Y` with
  `Q = T₃ + Y`; right-handed fields counted as left-handed conjugates, i.e. with `−Y`).
* The Witten SU(2) anomaly: the number of SU(2) doublets per generation is even.
* The chiral (ABJ) anomaly predicts `Γ(π⁰ → γγ) = (N_c/3)² α² m³ / (64 π³ f_π²)`; with
  `N_c = 3` it falls inside the measured error bar, with `N_c = 1` it does not.
-/

namespace WikiPhysics.Anomaly
open WikiPhysics

/-- Hypercharges: quark doublet, up singlet, down singlet, lepton doublet, electron singlet. -/
def yQ : ℚ := 1 / 6
def yu : ℚ := 2 / 3
def yd : ℚ := -1 / 3
def yL : ℚ := -1 / 2
def ye : ℚ := -1

/-- [SU(3)]² U(1): colour triplets — two from the doublet, minus the right-handed singlets. -/
theorem su3_su3_u1 : 2 * yQ - yu - yd = 0 := by norm_num [yQ, yu, yd]

/-- [SU(2)]² U(1): doublets — three colours of quark doublet plus the lepton doublet. -/
theorem su2_su2_u1 : 3 * yQ + yL = 0 := by norm_num [yQ, yL]

/-- [U(1)]³. -/
theorem u1_cubed :
    6 * yQ ^ 3 - 3 * yu ^ 3 - 3 * yd ^ 3 + 2 * yL ^ 3 - ye ^ 3 = 0 := by
  norm_num [yQ, yu, yd, yL, ye]

/-- Mixed gravitational–U(1). -/
theorem grav_u1 : 6 * yQ - 3 * yu - 3 * yd + 2 * yL - ye = 0 := by
  norm_num [yQ, yu, yd, yL, ye]

/-- Witten anomaly: 3 quark doublets (one per colour) + 1 lepton doublet = 4, an even number. -/
theorem witten_even : Even (3 + 1 : ℕ) := ⟨2, rfl⟩

/-- Charges: proton (uud) plus electron is neutral, `Q_p + Q_e = 0`. -/
theorem proton_electron : (2 * (2 / 3) + (-1 / 3) : ℚ) + (-1) = 0 := by norm_num

/-- Without the quarks the leptons alone would be anomalous: `2 yL³ − ye³ ≠ 0`. -/
theorem leptons_alone_anomalous : 2 * yL ^ 3 - ye ^ 3 ≠ 0 := by norm_num [yL, ye]

/-! ## π⁰ → γγ -/

/-- Fine-structure constant (CODATA, 1/137.036), pion mass and decay constant, in MeV. -/
noncomputable def alpha : ℝ := 1 / 137.036
def mpi : ℝ := 134.977
def fpi : ℝ := 92.1

/-- ABJ-anomaly prediction for the two-photon width, in eV, for `N_c` colours. -/
noncomputable def width (Nc : ℝ) : ℝ :=
  (Nc / 3) ^ 2 * alpha ^ 2 * mpi ^ 3 / (64 * Real.pi ^ 3 * fpi ^ 2) * 1e6

/-- Measured width (PrimEx-II), eV. -/
axiom Gamma_pi0 : ℝ
axiom Gamma_pi0_bar : (pm 7.80 0.12).mem Gamma_pi0

theorem pi3_bounds : (3.1415 : ℝ) ^ 3 < Real.pi ^ 3 ∧ Real.pi ^ 3 < (3.1416 : ℝ) ^ 3 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  constructor
  · exact pow_lt_pow_left₀ p1 (by norm_num) (by norm_num)
  · exact pow_lt_pow_left₀ p2 (by positivity) (by norm_num)

theorem nc3_within_error_bar : (pm 7.80 0.12).mem (width 3) := by
  obtain ⟨q1, q2⟩ := pi3_bounds
  have hden : 0 < 64 * Real.pi ^ 3 * fpi ^ 2 := by unfold fpi; positivity
  unfold width
  constructor
  · show (7.80 : ℝ) - 0.12 ≤ _
    rw [mul_comm _ (1e6 : ℝ), ← mul_div_assoc, le_div_iff₀ hden]
    unfold alpha mpi fpi
    nlinarith
  · show _ ≤ (7.80 : ℝ) + 0.12
    rw [mul_comm _ (1e6 : ℝ), ← mul_div_assoc, div_le_iff₀ hden]
    unfold alpha mpi fpi
    nlinarith

theorem nc1_outside_error_bar : ¬ (pm 7.80 0.12).mem (width 1) := by
  obtain ⟨q1, q2⟩ := pi3_bounds
  have hden : 0 < 64 * Real.pi ^ 3 * fpi ^ 2 := by unfold fpi; positivity
  intro h
  have h1 := h.1
  change (7.80 : ℝ) - 0.12 ≤ _ at h1
  unfold width at h1
  rw [mul_comm _ (1e6 : ℝ), ← mul_div_assoc, le_div_iff₀ hden] at h1
  unfold alpha mpi fpi at h1
  nlinarith

end WikiPhysics.Anomaly
