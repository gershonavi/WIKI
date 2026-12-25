import WikiPhysics.Basic

/-!
# Bohr–Sommerfeld model (מודל בוהר–זומרפלד)

Experimental inputs (axioms with the published bars):
* hydrogen `2S₁/₂–2P₃/₂` interval `9911.200(12) MHz` (Hagley & Pipkin 1994);
* hydrogen Lamb shift `2S₁/₂–2P₁/₂` `1057.845(9) MHz` (Lundeen & Pipkin);
* `α⁻¹ = 137.035999177(21)`, `m_p/m_e = 1836.15267343(11)`,
  `a_e = 0.00115965218059(13)` and `m_e` (CODATA / Basic).

Theory: Sommerfeld's relativistic formula (identical to Dirac's) gives, to
leading order, the n = 2 fine-structure interval `μc²α⁴/32` (`μ` the reduced
mass), and it makes `2S₁/₂` and `2P₁/₂` exactly degenerate.

Results:
* `lamb_excluded`: the Sommerfeld/Dirac degeneracy (zero Lamb shift) is
  excluded by the measured 1057.8 MHz;
* `fs_within_error_bar` (our ±0.5 % bar): the leading Sommerfeld interval
  10 943.3 MHz agrees with the measured `2P₃/₂–2P₁/₂ = 10 969.0 MHz`;
* `fs_excluded_at_permille`: but it is excluded at ±0.1 %;
* `fs_with_anomaly_within` (our ±10⁻⁴ bar): multiplying by `1 + 2a_e`
  (the electron's anomalous magnetic moment scales the spin–orbit
  interval) brings it to 10 968.7 MHz, within 10⁻⁴.
The higher-order Sommerfeld terms (+0.36 MHz) and the remaining QED terms are
not included; that is why the bars are ours and not the experimental ones.
-/

namespace WikiPhysics.BohrSommerfeld

open WikiPhysics

def S2P32_bar : Bar := pm 9911.200 0.012
def lamb_bar : Bar := pm 1057.845 0.009
noncomputable def alpha_bar : Bar := ⟨1 / 137.035999198, 1 / 137.035999156⟩
def mpme_bar : Bar := pm 1836.15267343 0.00000011
def ae_bar : Bar := pm 0.00115965218059 1.3e-13
axiom nuS2P32 : ℝ
axiom nuS2P32_in : S2P32_bar.mem nuS2P32
axiom nuLamb : ℝ
axiom nuLamb_in : lamb_bar.mem nuLamb
axiom alpha : ℝ
axiom alpha_in : alpha_bar.mem alpha
axiom mpme : ℝ
axiom mpme_in : mpme_bar.mem mpme
axiom ae : ℝ
axiom ae_in : ae_bar.mem ae

/-- Measured fine-structure interval `2P₃/₂ − 2P₁/₂ = (2S–2P₃/₂) + Lamb`, in MHz. -/
noncomputable def fsMeas : ℝ := nuS2P32 + nuLamb

/-- Sommerfeld leading-order interval `μc²α⁴/32`, in Hz (`μ = m_e/(1 + m_e/m_p)`). -/
noncomputable def fsSommerfeld : ℝ := (m_e * c ^ 2 / h) * alpha ^ 4 / (32 * (1 + 1 / mpme))

/-- Sommerfeld (= Dirac) puts `2S₁/₂` and `2P₁/₂` at the same energy. -/
theorem lamb_excluded : (0:ℝ) < nuLamb := by
  have := nuLamb_in.1; simp only [lamb_bar, pm] at this; linarith

lemma nu_bounds : (1.2355899651e20:ℝ) < m_e * c ^ 2 / h ∧ m_e * c ^ 2 / h < 1.2355899659e20 := by
  obtain ⟨m1, m2⟩ := m_e_bar
  unfold c h
  constructor
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith

lemma S_bounds : (1.0943e10:ℝ) < fsSommerfeld ∧ fsSommerfeld < 1.0944e10 := by
  obtain ⟨n1, n2⟩ := nu_bounds
  obtain ⟨a1, a2⟩ := alpha_in
  obtain ⟨r1, r2⟩ := mpme_in
  simp only [alpha_bar, mpme_bar, pm] at a1 a2 r1 r2
  have ha0 : (0:ℝ) ≤ 1 / 137.035999198 := by norm_num
  have h4l : (1 / 137.035999198 : ℝ) ^ 4 ≤ alpha ^ 4 := pow_le_pow_left₀ ha0 a1 4
  have h4h : alpha ^ 4 ≤ (1 / 137.035999156 : ℝ) ^ 4 := pow_le_pow_left₀ (le_trans ha0 a1) a2 4
  have hr0 : 0 < mpme := by linarith
  have hinv1 : 1 / mpme ≤ 1 / (1836.15267343 - 0.00000011) := one_div_le_one_div_of_le (by norm_num) r1
  have hinv2 : 1 / (1836.15267343 + 0.00000011) ≤ 1 / mpme := one_div_le_one_div_of_le hr0 r2
  have hinvpos : 0 < 1 / mpme := by positivity
  have hden : 0 < 32 * (1 + 1 / mpme) := by positivity
  have hnu0 : 0 < m_e * c ^ 2 / h := by linarith
  set nu := m_e * c ^ 2 / h
  set A := alpha ^ 4
  have hA0 : 0 < A := lt_of_lt_of_le (by norm_num) h4l
  unfold fsSommerfeld
  constructor
  · rw [lt_div_iff₀ hden]
    have p1 : (1.2355899651e20:ℝ) * (1 / 137.035999198) ^ 4 ≤ nu * A :=
      mul_le_mul n1.le h4l (by norm_num) hnu0.le
    have p2 : (1.0943e10:ℝ) * (32 * (1 + 1 / mpme)) ≤ 1.0943e10 * (32 * (1 + 1 / (1836.15267343 - 0.00000011))) := by
      nlinarith
    have p3 : (1.0943e10:ℝ) * (32 * (1 + 1 / (1836.15267343 - 0.00000011))) < 1.2355899651e20 * (1 / 137.035999198) ^ 4 := by
      norm_num
    linarith
  · rw [div_lt_iff₀ hden]
    have p1 : nu * A ≤ (1.2355899659e20:ℝ) * (1 / 137.035999156) ^ 4 :=
      mul_le_mul n2.le h4h hA0.le (by norm_num)
    have p2 : (1.0944e10:ℝ) * (32 * (1 + 1 / (1836.15267343 + 0.00000011))) ≤ 1.0944e10 * (32 * (1 + 1 / mpme)) := by
      nlinarith
    have p3 : (1.2355899659e20:ℝ) * (1 / 137.035999156) ^ 4 < 1.0944e10 * (32 * (1 + 1 / (1836.15267343 + 0.00000011))) := by
      norm_num
    linarith

lemma fs_bounds : (10969.024:ℝ) ≤ fsMeas ∧ fsMeas ≤ 10969.066 := by
  obtain ⟨a1, a2⟩ := nuS2P32_in; obtain ⟨b1, b2⟩ := nuLamb_in
  simp only [S2P32_bar, lamb_bar, pm] at a1 a2 b1 b2
  unfold fsMeas; constructor <;> linarith

/-- Our ±0.5 % bar: leading Sommerfeld fine structure agrees with experiment. -/
theorem fs_within_error_bar :
    fsMeas * 1e6 * (1 - 5e-3) ≤ fsSommerfeld ∧ fsSommerfeld ≤ fsMeas * 1e6 * (1 + 5e-3) := by
  obtain ⟨s1, s2⟩ := S_bounds; obtain ⟨f1, f2⟩ := fs_bounds
  constructor <;> nlinarith

/-- ...but not at ±0.1 %: the spin anomaly is missing. -/
theorem fs_excluded_at_permille : fsSommerfeld < fsMeas * 1e6 * (1 - 1e-3) := by
  obtain ⟨s1, s2⟩ := S_bounds; obtain ⟨f1, f2⟩ := fs_bounds
  nlinarith

/-- With the anomalous-moment factor `1 + 2a_e`, agreement within our ±10⁻⁴ bar. -/
theorem fs_with_anomaly_within :
    fsMeas * 1e6 * (1 - 1e-4) ≤ fsSommerfeld * (1 + 2 * ae) ∧
    fsSommerfeld * (1 + 2 * ae) ≤ fsMeas * 1e6 * (1 + 1e-4) := by
  obtain ⟨s1, s2⟩ := S_bounds; obtain ⟨f1, f2⟩ := fs_bounds
  obtain ⟨e1, e2⟩ := ae_in; simp only [ae_bar, pm] at e1 e2
  constructor <;> nlinarith

/-- Sommerfeld ellipses: semi-minor/semi-major = `k/n`, so `n = k` is a circle. -/
theorem ellipse_ratio (n k : ℝ) (hn : n ≠ 0) (hk : k = n) : k / n = 1 := by
  rw [hk]; exact div_self hn

end WikiPhysics.BohrSommerfeld
