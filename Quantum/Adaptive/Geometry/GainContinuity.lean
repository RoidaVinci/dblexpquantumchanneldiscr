import Quantum.Adaptive.Geometry.Gain
import Quantum.Memory.Cutoff.Cutoff

noncomputable section
open Set
namespace Quantum.Height
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] {A B : Space E F}

variable (e : LinearMap.id ∉ crossSpan A B)
include e

theorem gain_unit : MapsTo (gain A B) (Icc (0:ℝ) 1) (Icc 0 1) := by
  intro s hs
  obtain ⟨κ,k,u⟩ := progress e
  exact ⟨(add_nonneg hs.1 (mul_nonneg k.le (sub_nonneg.mpr hs.2))).trans (u s hs),
    gain_le_one ⟨_,realized_zero e s hs.1⟩⟩

theorem gain_order : MonotoneOn (gain A B) (Icc (0:ℝ) 1) :=
  (gain_mono e).mono Icc_subset_Ici_self

theorem gain_increment {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) (st : s ≤ t) :
    (gain A B t - gain A B s) * t ≤ t-s := by
  have a := cross_scale e ht.le (show s/t ∈ Icc (0:ℝ) 1 from
    ⟨div_nonneg hs ht.le,(div_le_one ht).mpr st⟩)
  rw [div_mul_cancel₀ _ ht.ne',div_mul_eq_mul_div,div_le_iff₀ ht] at a
  linarith only [a,mul_le_mul_of_nonneg_left (gain_le_one ⟨_,realized_zero e t ht.le⟩)
    (sub_nonneg.mpr st)]

theorem gain_dist {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) :
    |gain A B t-gain A B s| * s ≤ |t-s| := by
  rcases le_total t s with h | h
  · rw [abs_sub_comm,abs_sub_comm t,abs_of_nonneg (sub_nonneg.mpr h),
      abs_of_nonneg (sub_nonneg.mpr (gain_mono e ht hs.le h))]
    exact gain_increment e ht hs h
  · have n := sub_nonneg.mpr (gain_mono e hs.le ht h)
    rw [abs_of_nonneg n,abs_of_nonneg (sub_nonneg.mpr h)]
    exact (mul_le_mul_of_nonneg_left h n).trans (gain_increment e hs.le (hs.trans_le h) h)

theorem gain_cont : ContinuousOn (gain A B) (Ioo (0:ℝ) 1) := by
  intro s hs
  rw [Metric.continuousWithinAt_iff]
  intro ε p
  refine ⟨ε*s,mul_pos p hs.1,fun t ht h => ?_⟩
  rw [Real.dist_eq] at h ⊢
  exact lt_of_mul_lt_mul_right ((gain_dist e hs.1 ht.1.le).trans_lt h) hs.1.le

theorem finite_curve {d : ℕ} (h : HasHeight A B (d+1)) (hd : 1 < d+1) :
    Cutoff.Curve (gain A B) := by
  obtain ⟨_,_,D⟩ := drift h hd e
  exact Cutoff.of_drift D (gain_unit e) (gain_order e) (gain_cont e)

end Quantum.Height
