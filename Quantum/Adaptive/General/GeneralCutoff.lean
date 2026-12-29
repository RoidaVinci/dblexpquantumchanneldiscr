import Quantum.Adaptive.General.GeneralAttain

noncomputable section
open Set Quantum.Individual Quantum.Height Quantum.Cutoff
namespace Quantum.General
variable {E F I J : Type} [Fintype I] [Fintype J]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {A : Channel I E F} {B : Channel J E F} {C : ℝ} {m n : ℕ}

lemma risk_nonempty (D : Data A B C) (hm : 0 < m) (n : ℕ) : (risks A B m n).Nonempty := by
  obtain ⟨z,hz,_⟩ := common (achieve D hm n) ((step_maps D m).iterate n (by simp : (0:ℝ) ∈ Icc 0 1)).1
  exact ⟨z,hz⟩

theorem perfect_iff (D : Data A B C) (hm : 0 < m) (n : ℕ) :
    0 ∈ risks A B m n ↔ (step A B m)^[n] 0 = 1 := by
  constructor
  · rintro ⟨H,_,_,_,f,g,x,T,hx,h⟩
    have u := T.nonneg x
    have xy : Qubit.Pair 1 x x := ⟨hx,hx,by rw [inner_self_eq_norm_sq_to_K,hx];simp⟩
    have l := T.exact_upper D hm xy (by linarith [u.2]) (by linarith [u.1])
    exact ((step_maps D m).iterate n (by simp : (0:ℝ) ∈ Icc 0 1)).2.antisymm l
  · intro h
    obtain ⟨z,hz,p⟩ := common (achieve D hm n) (by rw [h];norm_num)
    rw [h] at p
    exact (show z = 0 from (bounded A B m n hz).antisymm' (by linarith)) ▸ hz

theorem cutoff_lower (D : Data A B C) (H : Curve (curve A B)) (hm : 0 < m)
    (slow : cutoff (curve A B) ≤ ↑(m:ℝ)) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ n, a*b^n ≤ optimum A B m n := by
  obtain ⟨s,hs,h⟩ := (H.barrier_iff hm).mp slow
  let r := costBase E C m / s^(2*m-1)
  have b := base_pos (E := E) D.pos hm
  have p := hs.1
  have q : 0 < r := by unfold r; positivity
  have S : Schedule A B m C (fun _ => s) (fun i => (1/s)*r^i) := by
    refine ⟨fun _ => ⟨p,hs.2.le⟩,fun _ => by positivity,by simp,fun _ => h,fun i => ?_⟩
    refine (step_cost (E := E) D.pos hm ⟨p,hs.2.le⟩ (show 0 < 1/s*r^i by positivity)).trans_eq ?_
    rw [pow_succ];unfold r;ring
  refine ⟨(1-s)*s,1/r,mul_pos (sub_pos.mpr hs.2) p,by positivity,fun n => ?_⟩
  apply le_csInf (risk_nonempty D hm n)
  rintro z ⟨H,_,_,_,f,g,x,T,hx,rfl⟩
  refine le_trans (le_of_eq ?_) (T.lower D hm S hx)
  rw [div_pow,one_pow];field_simp

theorem infinite_cutoff (e : LinearMap.id ∉ crossSpan (space A) (space B))
    (p : level (space A) (space B) n ≠ ⊥)
    (s : level (space A) (space B) (n+1) = level (space A) (space B) n) (hm : 0 < m) :
    ((∃ k : ℕ, 0 ∈ risks A B m k) ↔ ↑(m:ℝ) < cutoff (curve A B)) ∧
    (cutoff (curve A B) ≤ ↑(m:ℝ) → ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ k, a*b^k ≤ optimum A B m k) := by
  obtain ⟨_,D⟩ := data e
  obtain ⟨δ,l,_,u⟩ := stable_perfect p s
  have hit : ∃ t ∈ Ico (0:ℝ) 1, curve A B t = 1 :=
    ⟨1-δ,⟨sub_nonneg.mpr l.2,sub_lt_self _ l.1⟩,u⟩
  obtain ⟨κ,q,h⟩ := progress e
  have G := of_hit (gain_unit e) (gain_order e) (gain_cont e) (fun t ht =>
    (lt_add_of_pos_right _ (mul_pos q (sub_pos.mpr ht.2))).trans_le (h t (Ico_subset_Icc_self ht))) hit
  exact ⟨(exists_congr (perfect_iff D hm)).trans (G.finish_iff hm hit),cutoff_lower D G hm⟩

theorem finite_positive (e : LinearMap.id ∉ crossSpan (space A) (space B)) {d : ℕ}
    (h : HasHeight (space A) (space B) (d+1)) (hd : 1 < d+1) (hm : 0 < m) (n : ℕ) :
    0 < optimum A B m n := by
  obtain ⟨C,D⟩ := data e
  obtain ⟨_,_,R⟩ := drift h hd e
  have a (i : ℕ) : (step A B m)^[i] (1/2) ∈ Ico (0:ℝ) 1 := by
    induction i with
    | zero => norm_num
    | succ i ih => rw [Function.iterate_succ_apply'];exact R.step_mem (pow_co hm ih)
  have b := base_pos (E := E) D.pos hm
  have l := schedule D hm (by norm_num : (1:ℝ)/2 ∈ Ioc 0 1)
  have v := one_div_pos.mp (l.positive n)
  exact (mul_pos v (sub_pos.mpr (a n).2)).trans_le ((bounds D hm n).1 _ (by norm_num))

end Quantum.General
