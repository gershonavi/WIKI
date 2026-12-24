import WikiPhysics.Basic

/-!
# Atomic spacing — the X-ray density of diamond

The X-ray lattice constant fixes the atomic spacing, and with the number of atoms per cell it
fixes the density: diamond has 8 atoms in its cubic cell of edge a, so ρ = 8 M u / a³.
Comparing with the density measured by weighing is the classic check that the spacing read
from Bragg diffraction is right.

* Data taken as given: a = 3.56714 Å (diamond, room temperature), M = 12.011
  (natural carbon), u = 1.66053906660 × 10⁻²⁴ g.
* Experimental axiom: measured density of diamond, 3.515 g/cm³, with *our* bar ± 0.005.
* `diamond_within`: ρ = 8Mu/a³ lies inside the bar;
* `graphite_excluded`: the graphite cell (4 atoms, a = 2.4612 Å, c = 6.7079 Å,
  volume (√3/2)a²c) gives a density outside the diamond bar — here the hexagonal cell volume
  35.1893 Å³ is taken as given;
* `simple_cubic_excluded`: a simple cubic lattice with the same nearest-neighbour spacing
  (1.5445 Å) is far outside the bar.
-/

namespace WikiPhysics.AtomicSpacing

def M : ℝ := 12.011
def u : ℝ := 1.66053906660e-24

/-- Density in g/cm³ for `n` atoms in a cell of volume `v` Å³. -/
noncomputable def rho (n v : ℝ) : ℝ := n * M * u / (v * 1e-24)

def rhoBar : Bar := ⟨3.510, 3.520⟩
axiom rhoDiamond : ℝ
axiom rhoDiamond_measured : rhoBar.mem rhoDiamond

theorem diamond_within : rhoBar.mem (rho 8 (3.56714 ^ 3)) := by
  unfold rhoBar rho M u
  constructor <;> norm_num

theorem graphite_excluded : ¬ rhoBar.mem (rho 4 35.1893) := by
  unfold rhoBar rho M u
  rintro ⟨h, -⟩; norm_num at h

theorem simple_cubic_excluded : ¬ rhoBar.mem (rho 1 (1.5445 ^ 3)) := by
  unfold rhoBar rho M u
  rintro ⟨-, h⟩; norm_num at h

end WikiPhysics.AtomicSpacing
