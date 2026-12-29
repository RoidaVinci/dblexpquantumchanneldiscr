import Quantum.Noise.Replacement.HiddenLower
import Quantum.Memory.Individual.IndividualBridge

noncomputable section
open Set Real Quantum.Individual Quantum.Height Quantum.Sharing Quantum.Qubit Quantum.General
open scoped InnerProductSpace
namespace Quantum.Hidden
variable {E F I J H G : Type} [Fintype I] [Fintype J]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]
  {A : Channel I E F} {B : Channel J E F} {C t : ℝ} {n : ℕ} {p q : H → ℝ}

def reachable (A : Channel I E F) (B : Channel J E F) (n : ℕ) (t : ℝ) :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : FiniteDimensional ℂ H)
    (x y : H) (p q : H → ℝ), Pair t x y ∧ Ideal A B H n p q ∧ p x = 0 ∧ q y = 0

lemma decode_pair (test : reachable A B n t) (ht : t ∈ Ico (0:ℝ) 1)
    {U V : Submodule ℂ G} (a : Angle t U V) :
    ∃ f g : G → ℝ, Ideal A B G n f g ∧ (∀ u ∈ U, f u = 0) ∧ (∀ v ∈ V, g v = 0) := by
  obtain ⟨H,_,_,_,x,y,p,q,xy,T,hx,hy⟩ := test
  obtain ⟨D,u,v⟩ := Batch.decode ((Conversion.support_conversion U V t (Ico_subset_Icc_self ht)).mpr a)
  obtain ⟨R,l,r⟩ := Batch.prepare xy ht
  let M : Channel (Fin D.d) G H := ⟨fun i => R.toLinearMap.comp (D.channel.A i),
    by intro z; simpa using D.channel.total z⟩
  refine ⟨_,_,Ideal.record (p := fun _ => p) (q := fun _ => q) M (fun _ => T),?_,?_⟩
  · intro z hz
    apply Finset.sum_eq_zero
    intro i _
    obtain ⟨c,e⟩ := u z hz i
    change p (R (D.channel.A i z)) = 0
    rw [e,map_smul,l,T.good.1.scale,hx,mul_zero]
  · intro z hz
    apply Finset.sum_eq_zero
    intro i _
    obtain ⟨c,e⟩ := v z hz i
    change q (R (D.channel.A i z)) = 0
    rw [e,map_smul,r,T.good.2.scale,hy,mul_zero]

theorem attain (D : Data A B C) (n : ℕ) : reachable A B n ((curve A B)^[n] 0) := by
  induction n with
  | zero =>
    obtain ⟨x,y,_,xy,_⟩ := frame (by simp : (0:ℝ) ∈ Ico 0 1)
    obtain ⟨T,a,b⟩ := split_pair x y x 0 0 y (by simp) (by simp) (by simp [xy.cross])
    exact ⟨Mem,inferInstance,inferInstance,inferInstance,x,y,_,_,xy,Ideal.stop T 0,
      by simp [miss₀,a,both],by simp [miss₁,b,both]⟩
  | succ n ih =>
    let t := (curve A B)^[n] 0
    have ht : t ∈ Icc (0:ℝ) 1 := (gain_unit D.exclude).iterate n (by simp)
    rw [Function.iterate_succ_apply']
    rcases ht.2.eq_or_lt with e | lt
    · have eq : curve A B t = t := by
        obtain ⟨_,_,h⟩ := progress D.exclude
        exact ((gain_unit D.exclude ht).2.trans_eq e.symm).antisymm
          (by simpa [e] using h t ht)
      change reachable A B (n+1) (curve A B t)
      rw [eq]
      obtain ⟨H,_,_,_,x,y,p,q,xy,T,hx,hy⟩ := ih
      exact ⟨H,inferInstance,inferInstance,inferInstance,x,y,p,q,xy,T.extra 1,hx,hy⟩
    obtain ⟨x,y,a,b,f,w⟩ := optimal_pair D.exclude ht.1
    have angle := (support_test (by linarith [ht.1] : 1-t ≤ 1) x y).mp f
    rw [sub_sub_cancel] at angle
    obtain ⟨p,q,T,u,v⟩ := decode_pair ih ⟨ht.1,lt⟩ angle
    refine ⟨Ref (Size E) E,inferInstance,inferInstance,inferInstance,vec x,vec y,_,_,
      ⟨sq_unit (by rw [vec_mass,a]),sq_unit (by rw [vec_mass,b]),w⟩,Ideal.use T,?_,?_⟩
    · exact Finset.sum_eq_zero fun i _ => u _ ⟨A.A i,Submodule.subset_span ⟨i,rfl⟩,rfl⟩
    · exact Finset.sum_eq_zero fun i _ => v _ ⟨B.A i,Submodule.subset_span ⟨i,rfl⟩,rfl⟩

theorem common_input (test : reachable A B n t) (ht : 0 ≤ t) :
    ∃ z ∈ errors A B n, z ≤ (1-t)/2 := by
  obtain ⟨H,_,_,_,x,y,f,g,xy,T,fx,gy⟩ := test
  obtain ⟨hf,hg⟩ := T.good
  let r := √(2+2*t)
  have hr : 0 < r := by unfold r; positivity
  have rr : r^2 = 2+2*t := Real.sq_sqrt (by positivity)
  have u : ‖((r:ℂ)⁻¹)‖^2 = (2+2*t)⁻¹ := by simp [inv_pow,sq_abs,rr]
  let z := (r:ℂ)⁻¹ • (x+y)
  have hz : ‖z‖ = 1 := by
    apply sq_unit
    unfold z
    rw [norm_smul,mul_pow,u,@norm_add_sq ℂ,xy.cross,xy.left,xy.right]
    norm_num
    field_simp
    ring
  refine ⟨_,⟨H,inferInstance,inferInstance,inferInstance,f,g,z,T,hz,rfl⟩,?_⟩
  unfold z
  rw [hf.scale,hg.scale,u,← mul_add,div_le_div_iff_of_pos_right (by norm_num : (0:ℝ) < 2),
    inv_mul_le_iff₀ (by positivity)]
  have k := kill_error xy.flip hg.toEffect gy
  rw [add_comm y x] at k
  linarith only [kill_error xy hf.toEffect fx,k]

theorem upper (D : Data A B C) (n : ℕ) : clean A B n ≤ (1-(step A B 1)^[n] 0)/2 := by
  rw [step,Cutoff.update_one_receiver]
  obtain ⟨z,hz,h⟩ := common_input (attain D n)
    (((gain_unit D.exclude).iterate n) (by simp : (0:ℝ) ∈ Icc 0 1)).1
  exact (csInf_le ⟨0,fun _ e => (bounded A B e).1⟩ hz).trans h

end Quantum.Hidden
