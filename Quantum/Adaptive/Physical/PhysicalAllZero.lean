import Quantum.Adaptive.Physical.Physical

noncomputable section
open Set Quantum.Height Quantum.Qubit
open Quantum.Individual (Channel)
open scoped InnerProductSpace
namespace Quantum

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

namespace Height

/-- Two orthogonal reference tags preserve the distinction under arbitrary rows. -/
lemma tagged_zero [Nontrivial E] (A B : Space E F) :
    ∃ x y : Bool → E, mass x = 1 ∧ mass y = 1 ∧ dot x y = 0 ∧
      Angle 0 (support A x) (support B y) := by
  obtain ⟨u,hu⟩ := exists_ne (0:E)
  let v := (↑‖u‖:ℂ)⁻¹ • u
  have h : ‖v‖ = 1 := by simp [v,norm_smul,hu]
  let x := fun b : Bool => if b then v else 0
  let y := fun b : Bool => if b then 0 else v
  refine ⟨x,y,by simp [mass,x,h],by simp [mass,y,h],
    by simp [dot_sum,x,y],?_⟩
  rintro _ ⟨a,_,rfl⟩ _ ⟨b,_,rfl⟩
  change ‖dot (a ∘ x) (b ∘ y)‖ ≤ 0 * _ * _
  simp [dot_sum,x,y]

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]

theorem identity_gain_zero [Nontrivial E] {A B : Space E F} (e : LinearMap.id ∈ crossSpan A B) :
    gain A B 0 = 0 := by
  obtain ⟨x,y,mx,my,q,z⟩ := tagged_zero A B
  have r : 1 ∈ deficits A B (1-0) := by
    refine ⟨Bool,inferInstance,x,y,by rw [mx];norm_num,mx.trans my.symm,?_,?_⟩
    · rw [support_test (by norm_num),sub_sub_cancel]
      exact z
    · rw [vec_diff,mx,my,show ⟪vec x,vec y⟫_ℂ = 0 from q];norm_num
  obtain ⟨u,v,_,_,f,w⟩ := attained (s:=0) ⟨1,r⟩
  rw [support_test (by norm_num),sub_sub_cancel] at f
  have d : dot u v = 0 := by
    apply no_seed e
    intro a ha b hb
    have t : ‖dot (a ∘ u) (b ∘ v)‖ ≤ (0:ℝ)*‖vec (a ∘ u)‖*‖vec (b ∘ v)‖ :=
      f _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
    simpa using t
  exact w.symm.trans (by rw [d,Complex.zero_re])

end Height

variable {I J : Type} [Fintype I] [Fintype J]
  [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
  {A : Channel I E F} {B : Channel J E F} {m n : ℕ}

namespace General

theorem identity_iter_zero [Nontrivial E] (e : LinearMap.id ∈ crossSpan (space A) (space B))
    (hm : 0 < m) (n : ℕ) : (step A B m)^[n] 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,step,Cutoff.update,zero_pow hm.ne',curve,identity_gain_zero e]

theorem identity_overlap (e : LinearMap.id ∈ crossSpan (space A) (space B))
    (hm : 0 < m) {s : ℝ} (z : s ∈ overlaps A B m n) : s ≤ 0 := by
  obtain ⟨H,_,_,_,f,g,x,y,T,xy,fx,gy⟩ := z
  obtain ⟨D,d,h⟩ := identity_estimate e
  by_contra! p
  have w := T.identity_line hm d h (s/2) (by positivity) x y
  rw [xy.cross,Complex.ofReal_re,xy.left,xy.right,fx,gy,add_zero,mul_zero] at w
  linarith only [w,p]

end General

namespace FixedSymmetric

theorem achieve_zero [Nontrivial E] (A : Channel I E F) (B : Channel J E F) (m n : ℕ) :
    attainable A B m n 0 := by
  induction n with
  | zero => exact initial _ _ _
  | succ n ih =>
    obtain ⟨x,y,a,b,w,f⟩ := tagged_zero (space A) (space B)
    have r : Angle ((0:ℝ)^(m+1)) (support (space A) x) (support (space B) y) := by
      simpa using f
    obtain ⟨p,q,hw,u,v⟩ := storage ih (by simp) r
    refine ⟨Ref Bool E,inferInstance,inferInstance,inferInstance,vec x,vec y,_,_,
      ⟨sq_unit (by rw [vec_mass,a]),sq_unit (by rw [vec_mass,b]),by rw [Complex.ofReal_zero];exact w⟩,
      ⟨.device hw.program,.device hw.left hw.right hw.tree,
        after_good A hw.left,after_good B hw.right⟩,?_,?_⟩
    · exact Finset.sum_eq_zero fun i _ => u _ ⟨A.A i,Submodule.subset_span ⟨i,rfl⟩,rfl⟩
    · exact Finset.sum_eq_zero fun i _ => v _ ⟨B.A i,Submodule.subset_span ⟨i,rfl⟩,rfl⟩

end FixedSymmetric
end Quantum
