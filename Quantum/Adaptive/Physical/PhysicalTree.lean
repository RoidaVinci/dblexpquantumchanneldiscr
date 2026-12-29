import Quantum.Adaptive.Physical.PhysicalExtension
import Quantum.Memory.Sharing.FixedSymmetric
import Quantum.Adaptive.Records.ContinuousRecord

noncomputable section
open Finset Set Quantum.Height Quantum.Sharing Quantum.Capacity Quantum.Individual.Examples
open Quantum.Individual (Channel)
open scoped InnerProductSpace
namespace Quantum.Physical

variable {E F I J H G K : Type} [Fintype I] [Fintype J] [Fintype K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]
  {A : Channel I E F} {B : Channel J E F} {m n : ℕ} {ph : Bool} {f g : H → ℝ}

omit [FiniteDimensional ℂ G] in
lemma record_good (P : Channel K G H) (a : K → H → ℝ) (h : ∀ k, Good (a k)) :
    Good (fun x => ∑ k, a k (P.A k x)) := by
  classical
  have q (s : Finset K) : Form (fun x => ∑ k ∈ s, a k (P.A k x)) := by
    induction s using Finset.induction_on with
    | empty => simpa using Form.sq (0 : G →ₗ[ℂ] H)
    | @insert k s hk ih =>
      simp only [sum_insert hk]
      exact ((h k).form.comp (P.A k)).add ih
  exact ⟨(q univ).effect (fun x => (sum_le_sum (s := univ)
    (fun k _ => (h k).le (P.A k x))).trans_eq (P.total x)),q univ⟩

/-- Each memory is a physical Kraus channel with a joint extension of
equal marginals. Instruments are refined to their individual Kraus outcomes.
The flag is true while a storage boundary remains to be crossed. -/
inductive Tree (A : Channel I E F) (B : Channel J E F) (m : ℕ) :
    (H : Type) → [NormedAddCommGroup H] → [InnerProductSpace ℂ H] → [FiniteDimensional ℂ H] →
    ℕ → Bool → (H → ℝ) → (H → ℝ) → Prop where
  | stop {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
      (T : H →ₗᵢ[ℂ] Double H) (phase : Bool) :
      Tree A B m H 0 phase (fun x => ‖(T x).snd‖^2) (fun y => ‖(T y).fst‖^2)
  | memory {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
      [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]
      {n : ℕ} {f g : H → ℝ} {L R K : Type} [Fintype L] [Fintype R] [Fintype K]
      (M : Channel K G H) (X : OrthonormalBasis L ℂ G) (Y : OrthonormalBasis R ℂ H)
      (joint : Shareable m (matrix M X Y)) (cont : Tree A B m H n false f g) :
      Tree A B m G n true (M.apply f) (M.apply g)
  | record {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
      [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]
      {n : ℕ} {phase : Bool} {K : Type} [Fintype K] (P : Channel K G H) (a b : K → H → ℝ)
      (cont : ∀ j, Tree A B m H n phase (a j) (b j)) :
      Tree A B m G n phase (fun x => ∑ j, a j (P.A j x)) (fun y => ∑ j, b j (P.A j y))
  | device {K : Type} [Fintype K] {n : ℕ} {p q : Ref K F → ℝ}
      (cont : Tree A B m (Ref K F) n true p q) :
      Tree A B m (Ref K E) (n+1) false (after A p) (after B q)

theorem Tree.embed (h : Tree A B m H n ph f g) :
    General.Tree A B m H n ph f g ∧ Good f ∧ Good g := by
  induction h with
  | stop T phase =>
    exact ⟨.stop T phase,⟨(Qubit.stop_effect T).1,Form.sq (rightMap T)⟩,
      ⟨(Qubit.stop_effect T).2,Form.sq (leftMap T)⟩⟩
  | memory M X Y joint _ ih =>
    obtain ⟨S⟩ := ih.2.1.form.diagonal
    obtain ⟨T⟩ := ih.2.2.form.diagonal
    obtain ⟨L,_,⟨D⟩⟩ := extension_of_shareable joint S T
    exact ⟨.memory S T D ih.1,FixedSymmetric.pull_good M ih.2.1,FixedSymmetric.pull_good M ih.2.2⟩
  | record P a b _ ih =>
    exact ⟨.record (fun j => P.A j) a b P.total (General.record_gram P.A P.total)
      (fun j => (ih j).1),record_good P a (fun j => (ih j).2.1),record_good P b (fun j => (ih j).2.2)⟩
  | device _ ih =>
    exact ⟨.device ih.2.1 ih.2.2 ih.1,after_good A ih.2.1,after_good B ih.2.2⟩

lemma Tree.prepend (h : Tree A B m H n ph f g) (P : Channel K G H) :
    Tree A B m G n ph (P.apply f) (P.apply g) :=
  .record P (fun _ => f) (fun _ => g) (fun _ => h)

open MeasureTheory in
/-- Measurable classical records reduce to finite ones without changing either
error function. The branch effects follow from the physical continuations. -/
theorem Tree.integral {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {T : Ω → G →ₗ[ℂ] H} {a b : Ω → H → ℝ} (mass : ∀ x, ∫ ω, ‖T ω x‖^2 ∂μ = ‖x‖^2)
    (l : ∀ x, AEStronglyMeasurable (fun ω => a ω (T ω x)) μ)
    (r : ∀ x, AEStronglyMeasurable (fun ω => b ω (T ω x)) μ)
    (cont : ∀ᵐ ω ∂μ, Tree A B m H n ph (a ω) (b ω)) :
    Tree A B m G n ph (fun x => ∫ ω, a ω (T ω x) ∂μ) (fun x => ∫ ω, b ω (T ω x) ∂μ) := by
  have R := General.Instrument.of_good mass (cont.mono fun _ h => h.embed.2) l r
  obtain ⟨L,_,z,U,c,u,left,right⟩ := R.sample
    (S := {ω | Tree A B m H n ph (a ω) (b ω)}) cont
  rw [← funext left,← funext right]
  exact .record ⟨U,u⟩ (fun i => a (z i)) (fun i => b (z i)) c

lemma matrix_kernel {L R : Type} [Fintype L] [DecidableEq L] [Fintype R]
    (M : Channel K (V L) (V R)) :
    matrix M (EuclideanSpace.basisFun L ℂ) (EuclideanSpace.basisFun R ℂ) = kernel M := by
  unfold matrix kernel
  apply congrArg kraus
  funext i j k
  simp only [entries,coords,EuclideanSpace.basisFun_apply,EuclideanSpace.basisFun_repr]

theorem of_fixed (h : FixedSymmetric.Program A B m H n ph f g) : Tree A B (m+1) H n ph f g := by
  induction h with
  | stop T => exact .stop T false
  | memory P L _ ih =>
    have s := (matrix_kernel (symmetricMemory m)).symm ▸ symmetric_shareable m
    exact (Tree.memory (symmetricMemory m) _ _ s (ih.prepend L)).prepend P
  | device _ ih => exact .device ih

end Quantum.Physical
