import Quantum.Adaptive.General.GeneralExact

noncomputable section
open Set Real Quantum.Individual Quantum.Height Quantum.Sharing Quantum.Qubit
open Finset (sum_eq_zero)
open scoped InnerProductSpace
namespace Quantum.General
variable {E F I J H G : Type} [Fintype I] [Fintype J]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]
  {A : Channel I E F} {B : Channel J E F} {C t : ℝ} {m n : ℕ}

def attainable (A : Channel I E F) (B : Channel J E F) (m n : ℕ) (t : ℝ) :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : FiniteDimensional ℂ H)
    (x y : H) (f g : H → ℝ), Pair t x y ∧ Tree A B m H n false f g ∧ Good f ∧ Good g ∧
      f x = 0 ∧ g y = 0

lemma initial (A : Channel I E F) (B : Channel J E F) (m : ℕ) : attainable A B m 0 0 := by
  obtain ⟨x,y,_,xy,_⟩ := frame (by simp : (0:ℝ) ∈ Ico 0 1)
  obtain ⟨T,a,b⟩ := split_pair x y x 0 0 y (by simp) (by simp) (by simp [xy.cross])
  exact ⟨Mem,inferInstance,inferInstance,inferInstance,x,y,_,_,xy,Tree.stop T false,
    ⟨(stop_effect T).1,Form.sq (rightMap T)⟩,⟨(stop_effect T).2,Form.sq (leftMap T)⟩,
    by simp [a,both],by simp [b,both]⟩

lemma storage (test : attainable A B m n t) (ht : t ∈ Icc (0:ℝ) 1) (hm : 0 < m)
    {U V : Submodule ℂ G} (h : Angle (t^m) U V) :
    ∃ a b : G → ℝ, Tree A B m G n true a b ∧ Good a ∧ Good b ∧
      (∀ u ∈ U, a u = 0) ∧ (∀ v ∈ V, b v = 0) := by
  obtain ⟨H,_,_,_,x,y,f,g,xy,tree,hf,hg,fx,gy⟩ := test
  obtain ⟨L⟩ := hf.form.diagonal
  obtain ⟨R⟩ := hg.form.diagonal
  rcases ht.2.eq_or_lt with rfl | lt
  · have eq : x = y := by
      have k : ‖x-y‖^2 = 0 := by rw [@norm_sub_sq ℂ,xy.cross,xy.left,xy.right];norm_num
      exact sub_eq_zero.mp (by simpa using k)
    subst y
    let D : Encode ((1:ℝ)^m) (⊤ : Submodule ℂ G) ⊥ G :=
      ⟨LinearMap.id,0,by intros; simp,fun _ _ => rfl,fun z hz => by simpa using hz⟩
    let Z := symmetricExtension D (stdOrthonormalBasis ℂ G) L R xy fx gy
    have w : Good (fun _ : G => (0:ℝ)) := by
      have u : Form (fun _ : G => (0:ℝ)) := by simpa using Form.sq (0 : G →ₗ[ℂ] G)
      exact ⟨u.effect (fun _ => sq_nonneg _),u⟩
    refine ⟨_,_,Tree.memory L R Z tree,?_,?_,?_,?_⟩ <;> simp [fx,gy,w]
  · have r := Cutoff.pow_co hm (show t ∈ Ico (0:ℝ) 1 from ⟨ht.1,lt⟩)
    obtain ⟨d,⟨D⟩⟩ := make_encode r h
    let Z := symmetricExtension D (stdOrthonormalBasis ℂ (Conversion.Wide G d)) L R xy fx gy
    refine ⟨_,_,Tree.memory L R Z tree,?_,?_,?_,?_⟩
    · exact post_good D.r ⟨ht.1,lt⟩ hm (fun z => (D.bounds z).2) xy hf.toEffect fx
    · exact post_good D.l ⟨ht.1,lt⟩ hm (fun z => (D.bounds z).1) xy.flip hg.toEffect gy
    · intro u hu; simp [D.onU _ hu]
    · intro v hv; simp [D.onV _ hv]

theorem achieve (D : Data A B C) (hm : 0 < m) (n : ℕ) :
    attainable A B m n ((step A B m)^[n] 0) := by
  induction n with
  | zero => exact initial _ _ _
  | succ n ih =>
    let t := (step A B m)^[n] 0
    have ht : t ∈ Icc (0:ℝ) 1 := (step_maps D m).iterate n (by simp)
    have r := (Cutoff.pow_cc m ht).1
    obtain ⟨x,y,a,b,f,w⟩ := optimal_pair D.exclude r
    have angle := (support_test (by linarith : 1-t^m ≤ 1) x y).mp f
    rw [sub_sub_cancel] at angle
    obtain ⟨p,q,tree,hp,hq,u,v⟩ := storage ih ht hm angle
    rw [Function.iterate_succ_apply']
    refine ⟨Ref (Size E) E,inferInstance,inferInstance,inferInstance,vec x,vec y,_,_,
      ⟨sq_unit (by rw [vec_mass,a]),sq_unit (by rw [vec_mass,b]),w⟩,Tree.device hp hq tree,
      after_good A hp,after_good B hq,?_,?_⟩
    · exact sum_eq_zero fun i _ => u _ ⟨A.A i,Submodule.subset_span ⟨i,rfl⟩,rfl⟩
    · exact sum_eq_zero fun i _ => v _ ⟨B.A i,Submodule.subset_span ⟨i,rfl⟩,rfl⟩

theorem exact_max (D : Data A B C) (hm : 0 < m) (n : ℕ) :
    IsGreatest (overlaps A B m n) ((step A B m)^[n] 0) := by
  obtain ⟨H,_,_,_,x,y,f,g,xy,tree,_,_,fx,gy⟩ := achieve D hm n
  refine ⟨⟨H,inferInstance,inferInstance,inferInstance,f,g,x,y,tree,xy,fx,gy⟩,?_⟩
  rintro s ⟨G,_,_,_,a,b,u,v,T,uv,au,bv⟩
  exact T.exact_upper D hm uv au bv

theorem common (test : attainable A B m n t) (ht : 0 ≤ t) :
    ∃ z ∈ risks A B m n, z ≤ (1-t)/2 := by
  obtain ⟨H,_,_,_,x,y,f,g,xy,tree,hf,hg,fx,gy⟩ := test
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
  refine ⟨_,⟨H,inferInstance,inferInstance,inferInstance,f,g,z,tree,hz,rfl⟩,?_⟩
  unfold z
  rw [hf.scale,hg.scale,u,← mul_add,div_le_div_iff_of_pos_right (by norm_num : (0:ℝ) < 2),
    inv_mul_le_iff₀ (by positivity)]
  have k := kill_error xy.flip hg.toEffect gy
  rw [add_comm y x] at k
  linarith only [kill_error xy hf.toEffect fx,k]

theorem bounds (D : Data A B C) (hm : 0 < m) (n : ℕ) :
    (∀ s ∈ Ioo (0:ℝ) 1, Adaptive.price (step A B m) (1/costBase E C m) (2*m-1) s n *
      (1-(step A B m)^[n] s) ≤ optimum A B m n) ∧
    optimum A B m n ≤ (1-(step A B m)^[n] 0)/2 := by
  obtain ⟨z,hz,hi⟩ := common (achieve D hm n) ((step_maps D m).iterate n (by simp : (0:ℝ) ∈ Icc 0 1)).1
  exact ⟨fun _ hs => le_csInf ⟨_,hz⟩ (risk_lower D hm ⟨hs.1,hs.2.le⟩ n),
    (csInf_le ⟨_,bounded A B m n⟩ hz).trans hi⟩

end Quantum.General
