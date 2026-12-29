import Quantum.Adaptive.Rates.CrossoverIteration

noncomputable section
open Set Real Filter Topology
namespace Quantum.Cutoff

/-- A one-call conversion curve with superlinear decay of the deficit.
Only interior continuity is needed. -/
structure Curve (g : ℝ → ℝ) : Prop where
  unit : MapsTo g (Icc (0:ℝ) 1) (Icc 0 1)
  mono : MonotoneOn g (Icc (0:ℝ) 1)
  cont : ContinuousOn g (Ioo (0:ℝ) 1)
  advance : ∀ u ∈ Ico (0:ℝ) 1, u < g u
  quadratic : ∃ C : ℝ, 0 < C ∧ ∀ u ∈ Ico (0:ℝ) 1, 1-g u ≤ C*(1-u)^2

def domain (g : ℝ → ℝ) := {u | u ∈ Ioo (0:ℝ) 1 ∧ g u < 1}
def ratio (g : ℝ → ℝ) (u : ℝ) := log u / log (g u)

open Classical in
def cutoff (g : ℝ → ℝ) : WithTop ℝ :=
  if (domain g).Nonempty then ↑(sInf (ratio g '' domain g)) else ⊤

def update (g : ℝ → ℝ) (m : ℕ) (t : ℝ) := g (t^m)

variable {g : ℝ → ℝ} {h m : ℕ} {B κ u : ℝ}

theorem of_drift (D : Adaptive.Drift g h B κ) (unit : MapsTo g (Icc (0:ℝ) 1) (Icc 0 1))
    (mono : MonotoneOn g (Icc (0:ℝ) 1)) (cont : ContinuousOn g (Ioo (0:ℝ) 1)) : Curve g := by
  refine ⟨unit,mono,cont,fun u hu => ?_,B,by linarith [D.base],fun u hu => ?_⟩
  · exact (lt_add_of_pos_right u (mul_pos D.gain (sub_pos.mpr hu.2))).trans_le (D.progress u hu)
  · refine (D.deficit u hu).2.trans ?_
    rw [mul_comm B]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one (sub_nonneg.mpr hu.2.le) (by linarith [hu.1]) D.height)
      (by linarith [D.base])

theorem of_hit (unit : MapsTo g (Icc (0:ℝ) 1) (Icc 0 1))
    (mono : MonotoneOn g (Icc (0:ℝ) 1)) (cont : ContinuousOn g (Ioo (0:ℝ) 1))
    (advance : ∀ u ∈ Ico (0:ℝ) 1, u < g u) (hit : ∃ s ∈ Ico (0:ℝ) 1, g s = 1) : Curve g := by
  obtain ⟨s,hs,e⟩ := hit
  have p := sub_pos.mpr hs.2
  refine ⟨unit,mono,cont,advance,(1-s)⁻¹^2,by positivity,fun u hu => ?_⟩
  rcases le_total s u with a | a
  · have q := mono (Ico_subset_Icc_self hs) (Ico_subset_Icc_self hu) a
    exact (show 1-g u ≤ 0 by linarith).trans (by positivity)
  · rw [inv_pow,← div_eq_inv_mul]
    exact (show 1-g u ≤ 1 by linarith [hu.1,advance u hu]).trans
      ((one_le_div (by positivity)).mpr (pow_le_pow_left₀ p.le (by linarith) _))

lemma deficit_pow {z : ℝ} (hz : 0 ≤ z) (n : ℕ) : 1 - z^n ≤ n*(1-z) := by
  have a := one_add_mul_le_pow (show -2 ≤ z-1 by linarith) n
  rw [add_sub_cancel] at a
  linarith

namespace Curve
variable (H : Curve g)
include H

lemma pos (hu : u ∈ Ico (0:ℝ) 1) : 0 < g u := hu.1.trans_lt (H.advance u hu)

lemma above_one (hu : u ∈ domain g) : 1 < ratio g u := by
  have v := H.advance u ⟨hu.1.1.le,hu.1.2⟩
  rw [ratio,lt_div_iff_of_neg (log_neg (hu.1.1.trans v) hu.2),one_mul]
  exact Real.log_lt_log hu.1.1 v

lemma ratio_iff (hu : u ∈ domain g) (m : ℕ) : ratio g u ≤ m ↔ g u ^ m ≤ u := by
  have p := H.pos (show u ∈ Ico (0:ℝ) 1 from ⟨hu.1.1.le,hu.1.2⟩)
  rw [ratio,div_le_iff_of_neg (log_neg p hu.2),← Real.log_pow,
    Real.log_le_log_iff (pow_pos p _) hu.1.1]

lemma compact_bounds {C : ℝ} (c : 0 < C) (quad : ∀ x ∈ Ico (0:ℝ) 1, 1-g x ≤ C*(1-x)^2)
    (hm : 0 < m) (hu : u ∈ Ioo (0:ℝ) 1) (a : g u ^ m ≤ u) :
    u ∈ Icc (g 0 ^ m) (1-1/(m*C)) := by
  have p := H.pos (show u ∈ Ico (0:ℝ) 1 from ⟨hu.1.le,hu.2⟩)
  have t := sub_pos.mpr hu.2
  have q : 1-u ≤ (m:ℝ)*(C*(1-u)^2) :=
    (sub_le_sub_left a 1).trans ((deficit_pow p.le m).trans
      (mul_le_mul_of_nonneg_left (quad u ⟨hu.1.le,hu.2⟩) (by positivity)))
  constructor
  · exact (pow_le_pow_left₀ (H.pos (by simp : (0:ℝ) ∈ Ico 0 1)).le
      (H.mono (by simp) (Ioo_subset_Icc_self hu) hu.1.le) m).trans a
  · rw [le_sub_comm,div_le_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left _ t
    linarith

end Curve
end Quantum.Cutoff
