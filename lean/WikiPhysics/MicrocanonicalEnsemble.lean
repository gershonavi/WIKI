import WikiPhysics.Basic

/-!
# Microcanonical ensemble (אנסמבל מיקרו-קנוני)

Checks of the derivations and worked numbers in the article.

Exact counting (no data):
* `einstein_omega_3`: the multiplicities Ω(3, q) = C(q+2, 2) of an Einstein solid with three
  oscillators for q = 0…6 are 1, 3, 6, 10, 15, 21, 28;
* `contact_table`: for two such solids sharing q = 6 quanta, the products Ω_A Ω_B are
  28, 63, 90, 100, 90, 63, 28, and `contact_total`: they sum to 462 = C(11, 6) = Ω(6, 6)
  (the combined system is again microcanonical);
  (the large case N_A = 300, N_B = 200, q = 100 of the figure is not checked here).
* `spins_10`: C(10, n) for the ten-spin example; the maximum is C(10, 5) = 252.
* `einstein_T`: from S/k = (q+N) ln(q+N) − q ln q − N ln N one gets 1/(kT) = (1/ε) ln((q+N)/q);
  checked here in the inverted form: if e^{ε/kT} = (q+N)/q then q = N/(e^{ε/kT} − 1).
* `equipartition_gas`: from S = (3N/2) k ln E + … one has ∂S/∂E = 3Nk/(2E), so 1/T = 3Nk/(2E)
  gives E = (3/2) N k T; `ideal_gas_law`: from ∂S/∂V = Nk/V, P = NkT/V.
* `canonical_heat_capacity_nonneg`: C = Var(E)/(kT²) ≥ 0 in the canonical ensemble, whereas a
  bound self-gravitating system with E = −K has C = dE/dT < 0 (`virial_negative_C`).

Experiment (one axiom):
* `S_Ar` ∈ [154.6, 155.0] J mol⁻¹ K⁻¹: the standard molar entropy of argon gas at 298.15 K and
  1 bar. The CODATA key value is 154.846 ± 0.003 (quoted from memory); the bar used here is
  **ours**, about 60 times wider than the published uncertainty.
* `sackur_tetrode_within_error_bar`: the microcanonical (Sackur–Tetrode) entropy
  R(ln x + 5/2), x = (k_BT/P)(2πmk_BT)^{3/2}/h³, with exact SI h, k_B, N_A and the rounded argon
  atomic mass m = 6.6335 × 10⁻²⁶ kg, lies in (154.68, 154.90), inside the bar.
* `distinguishable_excluded`: without the 1/N! (distinguishable atoms) the entropy of one mole
  would exceed the bar by more than R(ln N_A − 1) > 49 R, so it is excluded.
-/

namespace WikiPhysics.MicrocanonicalEnsemble

noncomputable section

theorem einstein_omega_3 :
    (List.range 7).map (fun q => Nat.choose (q + 2) 2) = [1, 3, 6, 10, 15, 21, 28] := by
  first | rfl | decide

theorem contact_table :
    (List.range 7).map (fun q => Nat.choose (q + 2) 2 * Nat.choose (6 - q + 2) 2)
      = [28, 63, 90, 100, 90, 63, 28] := by
  first | rfl | decide

theorem contact_total :
    ((List.range 7).map (fun q => Nat.choose (q + 2) 2 * Nat.choose (6 - q + 2) 2)).sum
      = Nat.choose 11 6 := by
  first | rfl | decide

theorem spins_10 :
    (List.range 11).map (fun n => Nat.choose 10 n) = [1, 10, 45, 120, 210, 252, 210, 120, 45, 10, 1] := by
  first | rfl | decide

theorem einstein_T (q N y : ℝ) (hq : 0 < q) (hN : 0 < N) (hy : y = (q + N) / q) :
    q = N / (y - 1) := by
  have hq' : q ≠ 0 := hq.ne'
  have hN' : N ≠ 0 := hN.ne'
  have hy1 : y - 1 = N / q := by
    rw [hy]
    first | (field_simp; ring) | field_simp
  rw [hy1]
  first | (field_simp; ring) | field_simp

theorem equipartition_gas (N k T E : ℝ) (hE : 0 < E) (hT : 0 < T)
    (h : 1 / T = 3 * N * k / (2 * E)) : E = 3 / 2 * N * k * T := by
  rw [div_eq_div_iff hT.ne' (by positivity)] at h
  linarith

theorem ideal_gas_law (N k T V P : ℝ) (hV : 0 < V) (h : P / T = N * k / V) (hT : 0 < T) :
    P * V = N * k * T := by
  rw [div_eq_div_iff hT.ne' hV.ne'] at h
  linarith

/-- Canonical heat capacity as an energy variance: never negative. -/
theorem canonical_heat_capacity_nonneg (varE k T : ℝ) (hv : 0 ≤ varE) (hk : 0 < k) (hT : 0 < T) :
    0 ≤ varE / (k * T ^ 2) := by positivity

/-- Virial theorem for a bound gravitating gas: E = −K and K = (3/2) N k T, so dE/dT = −(3/2) N k. -/
theorem virial_negative_C (N k : ℝ) (hN : 0 < N) (hk : 0 < k) :
    HasDerivAt (fun T : ℝ => -(3 / 2 * N * k * T)) (-(3 / 2 * N * k)) 1 ∧ -(3 / 2 * N * k) < 0 := by
  constructor
  · have := ((hasDerivAt_id (1 : ℝ)).const_mul (3 / 2 * N * k)).neg
    convert this using 1 <;> simp
  · nlinarith [mul_pos hN hk]

/-! ### Argon: Sackur–Tetrode vs calorimetry -/

/-- Argon atomic mass, kg (rounded). -/
def mAr : ℝ := 6.6335e-26
def T0 : ℝ := 298.15
def P0 : ℝ := 1e5

/-- x² where x = (kT/P)(2πmkT)^{3/2}/h³ is the number of thermal volumes per atom. -/
def X : ℝ := (kB * T0 / P0) ^ 2 * (2 * Real.pi * mAr * kB * T0) ^ 3 / h ^ 6

/-- Sackur–Tetrode molar entropy, J/(mol K): R (½ ln X + 5/2). -/
def S_ST : ℝ := R * (Real.log X / 2 + 5 / 2)

def barAr : Bar := ⟨154.6, 155.0⟩

axiom S_Ar : ℝ
axiom S_Ar_measured : barAr.mem S_Ar

theorem log10_bounds : (2.3024 : ℝ) < Real.log 10 ∧ Real.log 10 < 2.3027 := by
  have h2a := Real.log_two_gt_d9
  have h2b := Real.log_two_lt_d9
  have hr : (0 : ℝ) < 1000 / 1024 := by norm_num
  have u := Real.log_le_sub_one_of_pos hr
  have l := Real.one_sub_inv_le_log_of_pos hr
  have u' : Real.log (1000 / 1024) ≤ -0.0234375 := by
    have : (1000 : ℝ) / 1024 - 1 = -0.0234375 := by norm_num
    linarith
  have l' : (-0.024 : ℝ) ≤ Real.log (1000 / 1024) := by
    have : (1 : ℝ) - (1000 / 1024)⁻¹ = -0.024 := by norm_num
    linarith
  have h3 : 3 * Real.log 10 = 10 * Real.log 2 + Real.log (1000 / 1024) := by
    calc 3 * Real.log 10 = Real.log ((10 : ℝ) ^ 3) := by rw [Real.log_pow]; norm_num
      _ = Real.log ((2 : ℝ) ^ 10 * (1000 / 1024)) := by norm_num
      _ = 10 * Real.log 2 + Real.log (1000 / 1024) := by
          rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
  generalize Real.log (1000 / 1024) = L at h3 u' l'
  generalize Real.log 2 = a at h3 h2a h2b
  constructor <;> linarith

/-- X = c₀ · π³ with an explicit rational c₀. -/
theorem X_eq : X = ((kB * T0 / P0) ^ 2 * (2 * mAr * kB * T0) ^ 3 / h ^ 6) * Real.pi ^ 3 := by
  unfold X; ring

theorem X_bounds : (0.98e14 : ℝ) < X ∧ X < 1.02e14 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hp : 0 < Real.pi := Real.pi_pos
  have c3lo : (3.1415 : ℝ) ^ 3 < Real.pi ^ 3 := by
    apply pow_lt_pow_left₀ p1 (by norm_num) (by norm_num)
  have c3hi : Real.pi ^ 3 < (3.1416 : ℝ) ^ 3 := by
    apply pow_lt_pow_left₀ p2 (by positivity) (by norm_num)
  rw [X_eq]
  have hc : (0 : ℝ) < (kB * T0 / P0) ^ 2 * (2 * mAr * kB * T0) ^ 3 / h ^ 6 := by
    unfold kB T0 P0 mAr h; positivity
  have v1 : (0.98e14 : ℝ) < ((kB * T0 / P0) ^ 2 * (2 * mAr * kB * T0) ^ 3 / h ^ 6) * (3.1415 : ℝ) ^ 3 := by
    unfold kB T0 P0 mAr h; norm_num
  have v2 : ((kB * T0 / P0) ^ 2 * (2 * mAr * kB * T0) ^ 3 / h ^ 6) * (3.1416 : ℝ) ^ 3 < 1.02e14 := by
    unfold kB T0 P0 mAr h; norm_num
  constructor
  · calc (0.98e14 : ℝ) < _ := v1
      _ < _ := by exact mul_lt_mul_of_pos_left c3lo hc
  · calc _ < ((kB * T0 / P0) ^ 2 * (2 * mAr * kB * T0) ^ 3 / h ^ 6) * (3.1416 : ℝ) ^ 3 :=
          mul_lt_mul_of_pos_left c3hi hc
      _ < 1.02e14 := v2

theorem logX_bounds : (32.21 : ℝ) < Real.log X ∧ Real.log X < 32.2578 := by
  obtain ⟨x1, x2⟩ := X_bounds
  obtain ⟨l1, l2⟩ := log10_bounds
  have hpow : Real.log ((10 : ℝ) ^ 14) = 14 * Real.log 10 := by rw [Real.log_pow]; norm_num
  constructor
  · have hlt : Real.log (0.98e14) < Real.log X := Real.log_lt_log (by norm_num) x1
    have hsplit : Real.log (0.98e14 : ℝ) = Real.log 0.98 + 14 * Real.log 10 := by
      rw [← hpow, ← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    have h98 : (1 : ℝ) - (0.98 : ℝ)⁻¹ ≤ Real.log 0.98 := Real.one_sub_inv_le_log_of_pos (by norm_num)
    have : (1 : ℝ) - (0.98 : ℝ)⁻¹ > -0.0205 := by norm_num
    linarith
  · have hlt : Real.log X < Real.log (1.02e14) := Real.log_lt_log (by linarith) x2
    have hsplit : Real.log (1.02e14 : ℝ) = Real.log 1.02 + 14 * Real.log 10 := by
      rw [← hpow, ← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    have h102 : Real.log 1.02 ≤ (1.02 : ℝ) - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    linarith

theorem R_value : R = 8.31446261815324 := by unfold R kB NA; norm_num

theorem S_ST_bounds : (154.68 : ℝ) < S_ST ∧ S_ST < 154.90 := by
  obtain ⟨a, b⟩ := logX_bounds
  unfold S_ST; rw [R_value]
  constructor <;> nlinarith

theorem sackur_tetrode_within_error_bar : barAr.mem S_ST := by
  obtain ⟨a, b⟩ := S_ST_bounds
  unfold barAr Bar.mem; constructor <;> linarith

/-- e < 2.7182818286, so e^50 < 6 × 10²³ < N_A, i.e. ln N_A > 50. -/
theorem log_NA_gt : (50 : ℝ) < Real.log NA := by
  have he := Real.exp_one_lt_d9
  have h50 : Real.exp 50 < NA := by
    have : Real.exp 50 = Real.exp 1 ^ 50 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    calc Real.exp 1 ^ 50 < (2.7182818286 : ℝ) ^ 50 :=
          pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
      _ < NA := by unfold NA; norm_num
  rw [Real.lt_log_iff_exp_lt (by unfold NA; norm_num)]
  exact h50

/-- Without 1/N!, one mole gains R (ln N_A − 1) > 49 R ≈ 407 J/(mol K): excluded. -/
theorem distinguishable_excluded : barAr.hi < S_ST + R * (Real.log NA - 1) := by
  obtain ⟨a, b⟩ := S_ST_bounds
  have hl := log_NA_gt
  rw [R_value]
  unfold barAr
  linarith

end

end WikiPhysics.MicrocanonicalEnsemble
