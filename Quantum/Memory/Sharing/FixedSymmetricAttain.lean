import Quantum.Memory.Sharing.FixedSymmetricChannel
import Quantum.Adaptive.General.GeneralAttain

noncomputable section
open Set Real Quantum.Height Quantum.Sharing Quantum.Qubit Quantum.Individual.Examples
open Quantum.Individual (Channel)
open Finset (sum_eq_zero)
open scoped InnerProductSpace
namespace Quantum.FixedSymmetric

variable {E F I J H G : Type} [Fintype I] [Fintype J]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]
  {A : Channel I E F} {B : Channel J E F} {C t : ℝ} {m n : ℕ}

/-- Explicit implementations with the same `symmetricMemory m` in each round.
The paper's sharing level is `m+1`. The encoders and decoders can depend on
the round. There is no classical record and no quantum bypass. -/
inductive Program (A : Channel I E F) (B : Channel J E F) (m : ℕ) :
    (H : Type) → [NormedAddCommGroup H] → [InnerProductSpace ℂ H] → [FiniteDimensional ℂ H] →
    ℕ → Bool → (H → ℝ) → (H → ℝ) → Prop where
  | stop {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
      (T : H →ₗᵢ[ℂ] Double H) :
      Program A B m H 0 false (fun x => ‖(T x).snd‖^2) (fun y => ‖(T y).fst‖^2)
  | memory {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
      [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]
      {n : ℕ} {f g : H → ℝ} {K : Type} [Fintype K]
      (P : Channel K G (V (Fin (m+2)))) (L : Channel Bool (V Bool) H)
      (cont : Program A B m H n false f g) :
      Program A B m G n true (store m P L f) (store m P L g)
  | device {K : Type} [Fintype K] {n : ℕ} {p q : Ref K F → ℝ}
      (cont : Program A B m (Ref K F) n true p q) :
      Program A B m (Ref K E) (n+1) false (after A p) (after B q)

/-- A common pair of error functions in the physical and general models. -/
structure Witness (A : Channel I E F) (B : Channel J E F) (m : ℕ) (H : Type)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (n : ℕ) (ph : Bool) (f g : H → ℝ) : Prop where
  program : Program A B m H n ph f g
  tree : General.Tree A B (m+1) H n ph f g
  left : Good f
  right : Good g

def attainable (A : Channel I E F) (B : Channel J E F) (m n : ℕ) (t : ℝ) :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : FiniteDimensional ℂ H)
    (x y : H) (f g : H → ℝ), Pair t x y ∧ Witness A B m H n false f g ∧ f x = 0 ∧ g y = 0

lemma initial (A : Channel I E F) (B : Channel J E F) (m : ℕ) : attainable A B m 0 0 := by
  obtain ⟨x,y,_,xy,_⟩ := frame (by simp : (0:ℝ) ∈ Ico 0 1)
  obtain ⟨T,a,b⟩ := split_pair x y x 0 0 y (by simp) (by simp) (by simp [xy.cross])
  exact ⟨Mem,inferInstance,inferInstance,inferInstance,x,y,_,_,xy,
    ⟨.stop T,.stop T false,⟨(stop_effect T).1,Form.sq (rightMap T)⟩,
      ⟨(stop_effect T).2,Form.sq (leftMap T)⟩⟩,by simp [a,both],by simp [b,both]⟩

omit [FiniteDimensional ℂ H] [FiniteDimensional ℂ G] in
lemma pull_good {L : Type} [Fintype L] (P : Channel L G H) {f : H → ℝ} (hf : Good f) :
    Good (P.apply f) := by
  have e : Form (P.apply f) := by
    obtain ⟨Z,_,_,_,T,w⟩ := hf.form
    let M : G →ₗ[ℂ] Ref L Z :=
      { toFun x := vec (fun j => T (P.A j x))
        map_add' := by intros; ext j; simp [vec]
        map_smul' := by intros; ext j; simp [vec] }
    refine ⟨_,inferInstance,inferInstance,inferInstance,M,fun x => ?_⟩
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun j _ => w _
  exact ⟨e.effect (fun x => (Finset.sum_le_sum (s := Finset.univ)
    (fun j _ => hf.le (P.A j x))).trans_eq (P.total x)),e⟩

lemma Witness.store {f g : H → ℝ} (w : Witness A B m H n false f g)
    (ht : t ∈ Icc (0:ℝ) 1) {x y : H} (xy : Pair t x y) (fx : f x = 0) (gy : g y = 0)
    {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [FiniteDimensional ℂ Z]
    {U W : Submodule ℂ G} (D : Encode (t^(m+1)) U W Z) :
    Witness A B m G n true (fun z => f y * ‖D.r z‖^2) (fun z => g x * ‖D.l z‖^2) := by
  let R := stdOrthonormalBasis ℂ Z
  obtain ⟨L,e,k⟩ := realizes ht D R xy w.left.toEffect w.right.toEffect fx gy
  obtain ⟨S⟩ := w.left.form.diagonal
  obtain ⟨T⟩ := w.right.form.diagonal
  refine ⟨?_,.memory S T (symmetricExtension D R S T xy fx gy) w.tree,?_,?_⟩
  · rw [← e,← k]
    exact .memory _ _ w.program
  · rw [← e]
    exact pull_good _ (pull_good _ (pull_good L w.left))
  · rw [← k]
    exact pull_good _ (pull_good _ (pull_good L w.right))

lemma storage (test : attainable A B m n t) (ht : t ∈ Icc (0:ℝ) 1)
    {U W : Submodule ℂ G} (h : Angle (t^(m+1)) U W) :
    ∃ a b : G → ℝ, Witness A B m G n true a b ∧
      (∀ u ∈ U, a u = 0) ∧ (∀ v ∈ W, b v = 0) := by
  obtain ⟨H,_,_,_,x,y,f,g,xy,w,fx,gy⟩ := test
  rcases ht.2.eq_or_lt with rfl | lt
  · have eq : x = y := by
      have k : ‖x-y‖^2 = 0 := by rw [@norm_sub_sq ℂ,xy.cross,xy.left,xy.right];norm_num
      exact sub_eq_zero.mp (by simpa using k)
    subst y
    let D : Encode ((1:ℝ)^(m+1)) (⊤ : Submodule ℂ G) ⊥ G :=
      ⟨LinearMap.id,0,by intros; simp,fun _ _ => rfl,fun z hz => by simpa using hz⟩
    exact ⟨_,_,w.store ht xy fx gy D,by simp [fx],by simp [gy]⟩
  · have r := Cutoff.pow_co (Nat.succ_pos m) (show t ∈ Ico (0:ℝ) 1 from ⟨ht.1,lt⟩)
    obtain ⟨d,⟨D⟩⟩ := make_encode r h
    refine ⟨_,_,w.store ht xy fx gy D,?_,?_⟩
    · intro u hu; simp [D.onU _ hu]
    · intro v hv; simp [D.onV _ hv]

/-- The physical channel attains the exact overlap of the full sharing model
for all finite Kraus pairs satisfying the cross-span condition. -/
theorem achieve (e : LinearMap.id ∉ crossSpan (space A) (space B)) (m n : ℕ) :
    attainable A B m n ((General.step A B (m+1))^[n] 0) := by
  obtain ⟨C,D⟩ := General.data e
  induction n with
  | zero => exact initial _ _ _
  | succ n ih =>
    let t := (General.step A B (m+1))^[n] 0
    have ht : t ∈ Icc (0:ℝ) 1 := (General.step_maps D (m+1)).iterate n (by simp)
    have r := (Cutoff.pow_cc (m+1) ht).1
    obtain ⟨x,y,a,b,f,w⟩ := optimal_pair D.exclude r
    have angle := (support_test (by linarith : 1-t^(m+1) ≤ 1) x y).mp f
    rw [sub_sub_cancel] at angle
    obtain ⟨p,q,hw,u,v⟩ := storage ih ht angle
    rw [Function.iterate_succ_apply']
    refine ⟨Ref (Size E) E,inferInstance,inferInstance,inferInstance,vec x,vec y,_,_,
      ⟨sq_unit (by rw [vec_mass,a]),sq_unit (by rw [vec_mass,b]),w⟩,
      ⟨.device hw.program,.device hw.left hw.right hw.tree,
        after_good A hw.left,after_good B hw.right⟩,?_,?_⟩
    · exact sum_eq_zero fun i _ => u _ ⟨A.A i,Submodule.subset_span ⟨i,rfl⟩,rfl⟩
    · exact sum_eq_zero fun i _ => v _ ⟨B.A i,Submodule.subset_span ⟨i,rfl⟩,rfl⟩

end Quantum.FixedSymmetric
