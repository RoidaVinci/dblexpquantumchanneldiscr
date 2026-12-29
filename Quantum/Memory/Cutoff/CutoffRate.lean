import Quantum.Memory.Cutoff.CutoffProgress

noncomputable section
open Set Real Filter Topology Quantum.Adaptive
namespace Quantum.Cutoff

variable {g : ℝ → ℝ} {h m : ℕ} {B κ : ℝ}

theorem update_one_receiver (g : ℝ → ℝ) : update g 1 = g := by
  funext t
  simp [update]

namespace Curve
variable (H : Curve g)
include H

theorem limit_iff (hm : 0 < m) :
    Tendsto (fun n : ℕ => (update g m)^[n] 0) atTop (𝓝 1) ↔ ↑(m:ℝ) < cutoff g := by
  refine ⟨fun e => ?_,fun a => (H.shared hm a).limit⟩
  by_contra! a
  obtain ⟨t,ht,p⟩ := H.iter_barrier hm a
  exact (not_le_of_gt ht.2) (le_of_tendsto e (Eventually.of_forall p))

theorem finish_iff (hm : 0 < m) (hit : ∃ s ∈ Ico (0:ℝ) 1, g s = 1) :
    (∃ n : ℕ, (update g m)^[n] 0 = 1) ↔ ↑(m:ℝ) < cutoff g := by
  constructor
  · rintro ⟨n,e⟩
    by_contra! a
    obtain ⟨t,ht,p⟩ := H.iter_barrier hm a
    exact (not_le_of_gt ht.2) (e ▸ p n)
  · intro a
    obtain ⟨s,hs,e⟩ := hit
    have u : Tendsto (fun n : ℕ => ((update g m)^[n] 0)^m) atTop (𝓝 1) :=
      by simpa using (((H.limit_iff hm).mpr a).pow m)
    obtain ⟨n,v⟩ := (u.eventually (lt_mem_nhds hs.2)).exists
    have p := pow_cc m ((H.shared hm a).iter_unit n)
    refine ⟨n+1,?_⟩
    rw [Function.iterate_succ_apply']
    exact (H.unit p).2.antisymm (e ▸ H.mono (Ico_subset_Icc_self hs) p v.le)

theorem drift (D : Drift g h B κ) (hm : 0 < m) (fast : ↑(m:ℝ) < cutoff g) :
    ∃ k : ℝ, Drift (update g m) h (B*(m:ℝ)^h) k := by
  obtain ⟨k,p,_,a⟩ := (H.shared hm fast).uniform
  have b : 0 < B := by linarith [D.base]
  have one : 1 ≤ (m:ℝ)^h := one_le_pow₀ (by exact_mod_cast hm)
  have c : B ≤ B*(m:ℝ)^h := le_mul_of_one_le_right b.le one
  refine ⟨k,D.height,D.base.trans c,p,a,fun t ht => ?_⟩
  have x := sub_nonneg.mpr ht.2.le
  have y := sub_nonneg.mpr (pow_co hm ht).2.le
  have q := D.deficit _ (pow_co hm ht)
  constructor
  · refine le_trans ?_ q.1
    exact div_le_div₀ (pow_nonneg y h) (pow_le_pow_left₀ x
      (sub_le_sub_left (pow_le_of_le_one ht.1 ht.2.le hm.ne') 1) h) b c
  · refine q.2.trans ?_
    calc
      _ ≤ (m*(1-t))^h * B := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ y (deficit_pow ht.1 m) _) b.le
      _ = _ := by rw [mul_pow]; ring

theorem drift_iff (D : Drift g h B κ) (hm : 0 < m) :
    (∃ C k : ℝ, Drift (update g m) h C k) ↔ ↑(m:ℝ) < cutoff g := by
  constructor
  · rintro ⟨C,k,d⟩
    apply (H.below_iff hm).mpr
    intro t ht
    exact (lt_add_of_pos_right t (mul_pos d.gain (sub_pos.mpr ht.2))).trans_le
      (d.progress _ ⟨ht.1.le,ht.2⟩)
  · exact fun a => ⟨_,H.drift D hm a⟩

theorem coefficient (D : Drift g h B κ) (hm : 0 < m) (fast : ↑(m:ℝ) < cutoff g) :
    ∃ L : ℝ, 0 < L ∧
      Tendsto (fun n : ℕ => loss ((update g m)^[n] 0) / (h:ℝ)^n) atTop (𝓝 L) ∧
      ∀ n : ℕ, |loss ((update g m)^[n] 0) - L*(h:ℝ)^n| ≤ log (B*(m:ℝ)^h) / ((h:ℝ)-1) := by
  obtain ⟨k,d⟩ := H.drift D hm fast
  obtain ⟨L,l,t,a⟩ := d.coefficient
  refine ⟨L,l,t,fun n => ?_⟩
  have hh : 1 < (h:ℝ) := by exact_mod_cast D.height
  have p : 0 < (h:ℝ)^n := pow_pos (by linarith) _
  have u := a n
  rw [show loss ((update g m)^[n] 0) / (h:ℝ)^n - L =
    (loss ((update g m)^[n] 0) - L*(h:ℝ)^n) / (h:ℝ)^n by field_simp,
    abs_div,abs_of_pos p,← div_div] at u
  exact (div_le_div_iff_of_pos_right p).mp u

end Curve
end Quantum.Cutoff
