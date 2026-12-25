import WikiPhysics.Basic

/-!
# Buffer-gas trap (מלכודת גז חוצץ)

**Experimental axiom**: the 1S–2S interval of positronium, measured by Fee et al. (1993)
as `1 233 607 216.4 ± 3.2 MHz` (published bar). The article uses the Bohr picture of
positronium (reduced mass `m/2`, binding `Ry/2 = 6.8 eV`) to explain the positronium-formation
threshold in N₂. The Bohr value `(3/8) R∞ c` (with `R∞ c = 3 289 841 960 250.8 kHz`) is
* **inside** *our* bar of relative width `± 10⁻⁴` (theorem `bohr_within_error_bar`), which is
  all the article needs (energies to 0.1 meV out of 6.8 eV);
* **outside** the published bar (theorem `bohr_outside_published_bar`): the 6.8·10⁻⁵
  relative difference is the relativistic and QED correction, which the Bohr model omits.

Other exact checks:
* reduced mass of positronium is `m/2`, so every level is half the hydrogen-like level;
* Ps-formation threshold in N₂: `15.581 − 6.8028 = 8.7782 eV` (ionization energy minus binding);
* annihilation lifetime `1/(π r₀² c n Z_eff)` at `10⁻⁶ torr` N₂, 300 K, `Z_eff = 30`
  (an approximate value, ours): between 135 s and 142 s;
* cyclotron frequency `eB/(2π mₑ)` at 0.1 T: between 2.799 and 2.800 GHz (with the CODATA bar
  of `mₑ` from `Basic`);
* accumulation `N(t) = Rτ(1 − e^{−t/τ})` never exceeds `Rτ`.
-/

namespace WikiPhysics.BufferGasTrap

open WikiPhysics Real

theorem reduced_mass_half (m : ℝ) (hm : m ≠ 0) : (m * m / (m + m)) / m = 1 / 2 := by
  field_simp; ring

/-- Bohr 1S–2S interval of Ps in MHz: `(1 − 1/4) · (R∞ c / 2)`. -/
noncomputable def nu_bohr : ℝ := (1 - 1 / 4) * (3289841960.2508 / 2)

axiom nu_measured : ℝ
def published_bar : Bar := pm 1233607216.4 3.2
axiom nu_measured_bar : published_bar.mem nu_measured

/-- Our bar: relative `± 10⁻⁴`. -/
noncomputable def our_bar : Bar := pm 1233607216.4 (1233607216.4 * 1e-4)

theorem bohr_within_error_bar : our_bar.mem nu_bohr := by
  simp only [our_bar, pm, Bar.mem, nu_bohr]; constructor <;> norm_num

theorem bohr_outside_published_bar : ¬ published_bar.mem nu_bohr := by
  simp only [published_bar, pm, Bar.mem, nu_bohr]; norm_num

theorem ps_threshold_N2 : (15.581:ℝ) - 13.605693122990 / 2 = 8.778153438505 := by norm_num

/-- Classical electron radius (m), CODATA 2022 value used as a definition. -/
def r0 : ℝ := 2.8179403205e-15

noncomputable def n_gas : ℝ := 1e-6 * 133.322 / (kB * 300)
noncomputable def tau_ann : ℝ := 1 / (π * r0 ^ 2 * c * n_gas * 30)

theorem tau_ann_bounds : (135:ℝ) < tau_ann ∧ tau_ann < 142 := by
  have h1 := Real.pi_gt_d2
  have h2 := Real.pi_lt_d2
  have hK : (0:ℝ) < r0 ^ 2 * c * n_gas * 30 := by
    unfold r0 c n_gas kB; norm_num
  have e : tau_ann = 1 / (π * (r0 ^ 2 * c * n_gas * 30)) := by unfold tau_ann; congr 1; ring
  have hv : r0 ^ 2 * c * n_gas * 30 = 2.8179403205e-15 ^ 2 * 299792458 * (1e-6 * 133.322 / (1.380649e-23 * 300)) * 30 := by
    unfold r0 c n_gas kB; ring
  have hpos : 0 < π * (r0 ^ 2 * c * n_gas * 30) := by positivity
  rw [e]
  constructor
  · rw [lt_div_iff₀ hpos, hv]; nlinarith
  · rw [div_lt_iff₀ hpos, hv]; nlinarith

theorem cyclotron_0p1T :
    (2.799e9:ℝ) < e * 0.1 / (2 * π * m_e) ∧ e * 0.1 / (2 * π * m_e) < 2.800e9 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have hm := m_e_bar
  have hmpos := m_e_pos
  have hpos : 0 < 2 * π * m_e := by positivity
  unfold e
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith [mul_lt_mul_of_pos_left h2 hmpos]
  · rw [div_lt_iff₀ hpos]; nlinarith [mul_lt_mul_of_pos_left h1 hmpos]

theorem accumulation_le (R τ t : ℝ) (hR : 0 ≤ R) (hτ : 0 < τ) :
    R * τ * (1 - Real.exp (-t / τ)) ≤ R * τ := by
  have h := Real.exp_pos (-t / τ)
  have : 0 ≤ R * τ := mul_nonneg hR hτ.le
  nlinarith

end WikiPhysics.BufferGasTrap
