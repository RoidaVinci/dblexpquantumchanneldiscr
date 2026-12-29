import Quantum.Adaptive.Physical.PhysicalAllZero

noncomputable section
open Set Quantum.Height
open Quantum.Individual (Channel)
namespace Quantum

variable {E F I J : Type} [Fintype I] [Fintype J]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  (A : Channel I E F) (B : Channel J E F) {m : ℕ}

theorem General.input_nontrivial (d : General.channelAction A ≠ General.channelAction B) :
    Nontrivial E := by
  obtain ⟨_,_,_,x,hx,_⟩ := General.distinguishing_probe d
  by_contra! h
  have z : x = 0 := by ext i; exact Subsingleton.elim _ _
  rw [z,norm_zero] at hx
  exact zero_ne_one hx

variable [Nontrivial E]

theorem FixedSymmetric.achieve_all (m n : ℕ) :
    FixedSymmetric.attainable A B m n ((General.step A B (m+1))^[n] 0) := by
  by_cases e : LinearMap.id ∈ crossSpan (space A) (space B)
  · rw [General.identity_iter_zero e (Nat.succ_pos m)]
    exact FixedSymmetric.achieve_zero A B m n
  exact FixedSymmetric.achieve e m n

namespace General

theorem exact_max_all (hm : 0 < m) (n : ℕ) :
    IsGreatest (overlaps A B m n) ((step A B m)^[n] 0) := by
  by_cases e : LinearMap.id ∈ crossSpan (space A) (space B)
  · rw [identity_iter_zero e hm]
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    obtain ⟨H,_,_,_,x,y,f,g,xy,w,fx,gy⟩ := FixedSymmetric.achieve_zero A B k n
    exact ⟨⟨H,inferInstance,inferInstance,inferInstance,f,g,x,y,w.tree,xy,fx,gy⟩,
      fun _ z => identity_overlap e hm z⟩
  obtain ⟨_,D⟩ := data e
  exact exact_max D hm n

theorem perfect_iff_all (hm : 0 < m) (n : ℕ) :
    0 ∈ risks A B m n ↔ (step A B m)^[n] 0 = 1 := by
  by_cases e : LinearMap.id ∈ crossSpan (space A) (space B)
  · rw [identity_iter_zero e hm]
    obtain ⟨R,r,h⟩ := identity_risks e
    have p : 0 < R := zero_lt_one.trans r
    exact ⟨fun z => False.elim ((not_lt_of_ge (h m hm n z)) (by positivity)),
      fun z => False.elim (zero_ne_one z)⟩
  obtain ⟨_,D⟩ := data e
  exact perfect_iff D hm n

end General

namespace FixedSymmetric

theorem exact_max_all (m n : ℕ) :
    IsGreatest {s | attainable A B m n s} ((General.step A B (m+1))^[n] 0) := by
  refine ⟨achieve_all A B m n,?_⟩
  rintro s ⟨H,_,_,_,x,y,f,g,xy,w,fx,gy⟩
  exact (General.exact_max_all A B (Nat.succ_pos m) n).2
    ⟨H,inferInstance,inferInstance,inferInstance,f,g,x,y,w.tree,xy,fx,gy⟩

theorem perfect_iff_all (m n : ℕ) :
    0 ∈ risks A B m n ↔ (General.step A B (m+1))^[n] 0 = 1 := by
  constructor
  · intro z
    exact (General.perfect_iff_all A B (Nat.succ_pos m) n).mp
      (Physical.risks_subset (Physical.fixed_subset z))
  · intro h
    have a := achieve_all A B m n
    rw [h] at a
    obtain ⟨z,hz,hg,r⟩ := common a (by simp)
    have v := General.bounded A B (m+1) n hg
    exact (show z = 0 by linarith) ▸ hz

end FixedSymmetric

namespace Physical

/-- Equations (8) and (C5) in nonzero input space. The recursion also holds for identical channels. -/
theorem exact_max_all (hm : 0 < m) (n : ℕ) :
    IsGreatest (overlaps A B m n) ((General.step A B m)^[n] 0) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨H,_,_,_,x,y,f,g,xy,w,fx,gy⟩ := FixedSymmetric.achieve_all A B k n
  refine ⟨⟨H,inferInstance,inferInstance,inferInstance,f,g,x,y,of_fixed w.program,xy,fx,gy⟩,?_⟩
  rintro s ⟨G,_,_,_,a,b,u,v,T,uv,au,bv⟩
  exact (General.exact_max_all A B hm n).2
    ⟨G,inferInstance,inferInstance,inferInstance,a,b,u,v,T.embed.1,uv,au,bv⟩

theorem perfect_iff_all (hm : 0 < m) (n : ℕ) :
    0 ∈ risks A B m n ↔ (General.step A B m)^[n] 0 = 1 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  exact ⟨fun z => (General.perfect_iff_all A B hm n).mp (risks_subset z),
    fun h => fixed_subset ((FixedSymmetric.perfect_iff_all A B k n).mpr h)⟩

omit [Nontrivial E] in
theorem exact_max_distinct (d : General.channelAction A ≠ General.channelAction B)
    (hm : 0 < m) (n : ℕ) : IsGreatest (overlaps A B m n) ((General.step A B m)^[n] 0) := by
  let _ := General.input_nontrivial A B d
  exact exact_max_all A B hm n

end Physical
end Quantum
