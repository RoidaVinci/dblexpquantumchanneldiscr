import Quantum.Memory.Cutoff.CutoffBarrier

noncomputable section
open Set Real Filter Topology
namespace Quantum.Cutoff.Curve

variable {g : ℝ → ℝ} {m : ℕ} (H : Curve g)
include H

theorem shared (hm : 0 < m) (fast : ↑(m:ℝ) < cutoff g) : Curve (update g m) := by
  refine ⟨H.update_unit m,H.update_mono m,H.update_cont hm,fun t ht => ?_,?_⟩
  · rcases ht.1.eq_or_lt with e | p
    · subst t
      exact H.pos (pow_co hm ht)
    · exact (H.below_iff hm).mp fast t ⟨p,ht.2⟩
  · obtain ⟨C,c,q⟩ := H.quadratic
    refine ⟨C*m^2,by positivity,fun t ht => ?_⟩
    calc
      _ ≤ C*(1-t^m)^2 := q _ (pow_co hm ht)
      _ ≤ C*(m*(1-t))^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (sub_nonneg.mpr (pow_co hm ht).2.le) (deficit_pow ht.1 m) 2) c.le
      _ = _ := by ring

theorem uniform : ∃ k : ℝ, 0 < k ∧ k ≤ 1/2 ∧ ∀ t ∈ Ico (0:ℝ) 1, t+k*(1-t) ≤ g t := by
  obtain ⟨C,c,q⟩ := H.quadratic
  have p := H.pos (show (0:ℝ) ∈ Ico 0 1 by simp)
  have p' := (H.unit (show (0:ℝ) ∈ Icc 0 1 by simp)).2
  let b := max (1/2:ℝ) (1-1/(2*C))
  have bb : b < 1 := max_lt (by norm_num) (sub_lt_self _ (by positivity))
  have ab : g 0/2 ≤ b := le_max_of_le_left (by linarith)
  have sub : Icc (g 0/2) b ⊆ Ioo (0:ℝ) 1 :=
    fun _ h => ⟨lt_of_lt_of_le (by positivity) h.1,h.2.trans_lt bb⟩
  obtain ⟨z,hz,minimal⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ab)
    ((H.cont.mono sub).sub continuousOn_id)
  have zp := sub_pos.mpr (H.advance z ⟨(sub hz).1.le,(sub hz).2⟩)
  let k := min (g 0/2) (g z - z)
  have ka : k ≤ g 0/2 := min_le_left _ _
  have kp : 0 < k := lt_min (by positivity) zp
  have kb : k ≤ 1/2 := by linarith
  refine ⟨k,kp,kb,fun t ht => ?_⟩
  have kt : k*(1-t) ≤ k := mul_le_of_le_one_right kp.le (by linarith [ht.1])
  rcases le_total t (g 0/2) with a | a
  · have d := H.mono (by simp) (Ico_subset_Icc_self ht) ht.1
    linarith
  rcases le_total t b with d | d
  · have e : g z-z ≤ g t-t := minimal ⟨a,d⟩
    have f : k ≤ g z-z := min_le_right _ _
    linarith
  · have x : 1-1/(2*C) ≤ t := (le_max_right _ _).trans d
    have y : 1-t ≤ 1/(2*C) := by linarith
    rw [le_div_iff₀ (by positivity)] at y
    have e := mul_le_mul_of_nonneg_right y (sub_nonneg.mpr ht.2.le)
    have f := mul_le_mul_of_nonneg_right kb (sub_nonneg.mpr ht.2.le)
    linarith [q t ht]

lemma iter_unit (n : ℕ) : g^[n] 0 ∈ Icc (0:ℝ) 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply']; exact H.unit ih

theorem geometric : ∃ k : ℝ, 0 < k ∧ k ≤ 1/2 ∧ ∀ n : ℕ, 1 - g^[n] 0 ≤ (1-k)^n := by
  obtain ⟨k,p,b,a⟩ := H.uniform
  refine ⟨k,p,b,fun n => ?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',pow_succ]
    have x := H.iter_unit n
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (show 0 ≤ 1-k by linarith))
    rcases x.2.eq_or_lt with e | e
    · rw [e]
      have u : g 1 = 1 := by simpa [update] using H.update_one 1
      simp [u]
    · linarith [a _ ⟨x.1,e⟩]

theorem limit : Tendsto (fun n : ℕ => g^[n] 0) atTop (𝓝 1) := by
  obtain ⟨k,p,b,a⟩ := H.geometric
  have u := tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 1-k by linarith) (by linarith)
  have v : Tendsto (fun n : ℕ => 1 - (1-k)^n) atTop (𝓝 1) :=
    by simpa using (tendsto_const_nhds (x := (1:ℝ))).sub u
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le v tendsto_const_nhds
    (fun n => by linarith [a n]) (fun n => (H.iter_unit n).2)

end Quantum.Cutoff.Curve
