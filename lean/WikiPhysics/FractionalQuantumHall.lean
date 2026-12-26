import WikiPhysics.Basic

/-!
# Fractional quantum Hall effect (אפקט הול הקוונטי השברי)

Checks of the worked examples of the article (exact SI values of `h` and `e`).

* **von Klitzing constant** `R_K = h/e²` between 25812.807 and 25812.808 Ω; the plateau
  resistance `R_K/ν` at `ν = 1/3` between 77438.42 and 77438.43 Ω, at `ν = 2/5` between
  64532.01 and 64532.02 Ω.
* **Filling factor** `ν = n h/(eB)`: with `n = 10¹⁵ m⁻²`, `ν = 1` at `B = nh/e` between 4.135 and
  4.136 T, and `ν = 1/3` at three times that.
* **Laughlin flux argument**: threading one flux quantum `h/e` through a Hall conductor with
  `σ_xy = ν e²/h` transfers charge `ν e` (symbolic).
* **Laughlin filling**: if `N_φ = m(N − 1)`, then `N/N_φ = 1/m + 1/(m(N−1))` (symbolic), which
  tends to `1/m`.
* **Composite fermions**: with `ν = p/(2p + 1)` the effective field `B* = B(1 − 2ν)` equals
  `B/(2p + 1)`; for `ν = p/(2p − 1)` it equals `−B/(2p − 1)` (symbolic).

**Experimental axiom**: the quasiparticle charge at `ν = 1/3` measured from shot noise
(Weizmann and Saclay, 1997), `e*/e = 0.33`, with a bar of `± 0.03` that is *ours* (the papers
report agreement with 1/3 at the level of several percent; we do not quote their exact bars).
The Laughlin value `1/3` lies inside (`charge_within_error_bar`), and an electron charge
(`e*/e = 1`) lies outside (`electron_charge_outside_error_bar`).
-/

namespace WikiPhysics.FractionalQuantumHall

open WikiPhysics

noncomputable def RK : ℝ := h / e ^ 2

theorem RK_bounds : 25812.807 < RK ∧ RK < 25812.808 := by
  unfold RK h e; constructor <;> norm_num

theorem plateau_third : 77438.42 < RK / (1 / 3) ∧ RK / (1 / 3) < 77438.43 := by
  unfold RK h e; constructor <;> norm_num

theorem plateau_two_fifths : 64532.01 < RK / (2 / 5) ∧ RK / (2 / 5) < 64532.02 := by
  unfold RK h e; constructor <;> norm_num

noncomputable def Bnu1 : ℝ := 1e15 * h / e

theorem Bnu1_bounds : 4.135 < Bnu1 ∧ Bnu1 < 4.136 := by
  unfold Bnu1 h e; constructor <;> norm_num

/-- Charge transferred by one flux quantum. -/
theorem flux_insertion (ν hP q : ℝ) (h1 : hP ≠ 0) (h2 : q ≠ 0) :
    (ν * q ^ 2 / hP) * (hP / q) = ν * q := by
  first | (field_simp; ring) | field_simp

theorem laughlin_filling (m N : ℝ) (hm : m ≠ 0) (hN : N - 1 ≠ 0) :
    N / (m * (N - 1)) = 1 / m + 1 / (m * (N - 1)) := by
  first | (field_simp; ring) | field_simp

theorem cf_principal (B p : ℝ) (hp : 2 * p + 1 ≠ 0) :
    B * (1 - 2 * (p / (2 * p + 1))) = B / (2 * p + 1) := by
  first | (field_simp; ring) | field_simp

theorem cf_reverse (B p : ℝ) (hp : 2 * p - 1 ≠ 0) :
    B * (1 - 2 * (p / (2 * p - 1))) = -B / (2 * p - 1) := by
  first | (field_simp; ring) | field_simp

axiom chargeRatio : ℝ
/-- `e*/e = 0.33 ± 0.03` (our bar). -/
axiom chargeRatio_bar : (pm 0.33 0.03).mem chargeRatio

theorem charge_within_error_bar : (pm 0.33 0.03).mem (1 / 3) := by
  unfold pm Bar.mem; constructor <;> norm_num

theorem electron_charge_outside_error_bar : ¬ (pm 0.33 0.03).mem 1 := by
  unfold pm Bar.mem; norm_num

end WikiPhysics.FractionalQuantumHall
