import Quantum.Memory.Cutoff.CutoffAttain

noncomputable section
open Set Real Filter Topology
namespace Quantum.Cutoff

variable {g : ℝ → ℝ} {m : ℕ} {u t : ℝ}

lemma pow_co (hm : 0 < m) (ht : t ∈ Ico (0:ℝ) 1) : t^m ∈ Ico (0:ℝ) 1 :=
  ⟨pow_nonneg ht.1 _,pow_lt_one₀ ht.1 ht.2 hm.ne'⟩

lemma pow_oo (hm : 0 < m) (ht : t ∈ Ioo (0:ℝ) 1) : t^m ∈ Ioo (0:ℝ) 1 :=
  ⟨pow_pos ht.1 _,pow_lt_one₀ ht.1.le ht.2 hm.ne'⟩

lemma pow_cc (m : ℕ) (ht : t ∈ Icc (0:ℝ) 1) : t^m ∈ Icc (0:ℝ) 1 :=
  ⟨pow_nonneg ht.1 _,pow_le_one₀ ht.1 ht.2⟩

namespace Curve
variable (H : Curve g)
include H

lemma update_unit (m : ℕ) : MapsTo (update g m) (Icc (0:ℝ) 1) (Icc 0 1) :=
  fun _ h => H.unit (pow_cc m h)

lemma update_mono (m : ℕ) : MonotoneOn (update g m) (Icc (0:ℝ) 1) := by
  intro x hx y hy h
  exact H.mono (pow_cc _ hx) (pow_cc _ hy) (pow_le_pow_left₀ hx.1 h _)

lemma update_cont (hm : 0 < m) : ContinuousOn (update g m) (Ioo (0:ℝ) 1) :=
  H.cont.comp (continuousOn_id.pow m) (fun _ ht => pow_oo hm ht)

lemma update_one (m : ℕ) : update g m 1 = 1 := by
  have a := H.unit (by simp : (1:ℝ) ∈ Icc 0 1)
  by_contra ne
  have b : g 1 < 1 := lt_of_le_of_ne a.2 (by simpa [update] using ne)
  exact (not_le_of_gt (H.advance _ ⟨a.1,b⟩)) (H.mono a (by simp) a.2)

theorem barrier_iff (hm : 0 < m) :
    cutoff g ≤ ↑(m:ℝ) ↔ ∃ t ∈ Ioo (0:ℝ) 1, update g m t ≤ t := by
  rw [H.at_least_iff]
  constructor
  · rintro ⟨u,a,b⟩
    have p := H.pos (show u ∈ Ico (0:ℝ) 1 from ⟨a.1.1.le,a.1.2⟩)
    exact ⟨g u,⟨p,a.2⟩, H.mono (pow_cc m (H.unit (Ioo_subset_Icc_self a.1)))
      (Ioo_subset_Icc_self a.1) b⟩
  · rintro ⟨t,a,b⟩
    exact ⟨t^m,⟨pow_oo hm a,b.trans_lt a.2⟩,
      pow_le_pow_left₀ (H.update_unit m (Ioo_subset_Icc_self a)).1 b m⟩

theorem below_iff (hm : 0 < m) :
    ↑(m:ℝ) < cutoff g ↔ ∀ t ∈ Ioo (0:ℝ) 1, t < update g m t := by
  rw [← not_le,H.barrier_iff hm]
  push Not
  rfl

theorem barrier (hm : 0 < m) (h : cutoff g ≤ ↑(m:ℝ)) :
    ∃ t ∈ Ioo (0:ℝ) 1, update g m t ≤ t ∧
      ∀ x ∈ Icc (0:ℝ) t, ∀ n : ℕ, (update g m)^[n] x ∈ Icc (0:ℝ) t := by
  obtain ⟨t,ht,a⟩ := (H.barrier_iff hm).mp h
  refine ⟨t,ht,a,fun x hx n => ?_⟩
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have e : (update g m)^[n] x ∈ Icc (0:ℝ) 1 := ⟨ih.1,ih.2.trans ht.2.le⟩
    exact ⟨(H.update_unit m e).1,(H.update_mono m e (Ioo_subset_Icc_self ht) ih.2).trans a⟩

theorem iter_barrier (hm : 0 < m) (h : cutoff g ≤ ↑(m:ℝ)) :
    ∃ t ∈ Ioo (0:ℝ) 1, ∀ n : ℕ, (update g m)^[n] 0 ≤ t := by
  obtain ⟨t,ht,_,a⟩ := H.barrier hm h
  exact ⟨t,ht,fun n => (a 0 ⟨le_rfl,ht.1.le⟩ n).2⟩

end Curve
end Quantum.Cutoff
