import Quantum.Experiments.Control.ControlDistance
import Quantum.Noise.Crossover.CrossoverReset
import Quantum.Memory.Individual.IndividualTree

noncomputable section
open Set Finset Quantum.Height Quantum.Individual Quantum.Sharing Quantum.Control Quantum.Crossover
namespace Quantum.Hidden

variable {E F H I J D : Type} [Fintype I] [Fintype J] [Fintype D]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- `n` is a budget. Unused calls can be ignored. At a record the continuation
may depend on the classical outcome. At a device call there is one continuation. -/
inductive Ideal (A : Channel I E F) (B : Channel J E F) : (H : Type) →
    [NormedAddCommGroup H] → [InnerProductSpace ℂ H] → [FiniteDimensional ℂ H] →
    ℕ → (H → ℝ) → (H → ℝ) → Prop where
  | stop {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
      (T : H →ₗᵢ[ℂ] Double H) (n : ℕ) : Ideal A B H n (miss₀ T) (miss₁ T)
  | record {H G L : Type} [Fintype L]
      [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
      [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]
      {n : ℕ} {p q : L → G → ℝ} (T : Channel L H G)
      (next : ∀ i, Ideal A B G n (p i) (q i)) : Ideal A B H n (branch T p) (branch T q)
  | use {K : Type} [Fintype K] {n : ℕ} {p q : Ref K F → ℝ}
      (next : Ideal A B (Ref K F) n p q) :
      Ideal A B (Ref K E) (n+1) (after A p) (after B q)

def event {K : Type} [Fintype K] (A : Channel I E F) (W : Channel D E F)
    (p : List Bool → Ref K F → ℝ) (l : List Bool) :=
  if l.headD false then after W (p l.tail) else after A (p l.tail)

/-- `true` selects a common replacement channel. The continuation receives
neither the replacement bit nor the hidden Kraus index. -/
inductive Circuit (A : Channel I E F) (B : Channel J E F) (W : Channel D E F) : (H : Type) →
    [NormedAddCommGroup H] → [InnerProductSpace ℂ H] → [FiniteDimensional ℂ H] →
    ℕ → (List Bool → H → ℝ) → (List Bool → H → ℝ) → Prop where
  | stop {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
      (T : H →ₗᵢ[ℂ] Double H) (n : ℕ) : Circuit A B W H n (fun _ => miss₀ T) (fun _ => miss₁ T)
  | record {H G L : Type} [Fintype L]
      [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
      [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]
      {n : ℕ} {p q : L → List Bool → G → ℝ} (T : Channel L H G)
      (next : ∀ i, Circuit A B W G n (p i) (q i)) :
      Circuit A B W H n (fun l => branch T (fun i => p i l)) (fun l => branch T (fun i => q i l))
  | use {K : Type} [Fintype K] {n : ℕ} {p q : List Bool → Ref K F → ℝ}
      (next : Circuit A B W (Ref K F) n p q) :
      Circuit A B W (Ref K E) (n+1) (event A W p) (event B W q)

variable {A : Channel I E F} {B : Channel J E F} {W : Channel D E F}
  {n : ℕ} {f g : List Bool → H → ℝ} {p q : H → ℝ}

theorem Circuit.simulate (T : Circuit A B W H n f g) (l : List Bool) (h : l.length = n) :
    Ideal A B H (surviving l) (f l) (g l) := by
  induction T generalizing l with
  | stop T => exact .stop T _
  | record T _ ih => exact .record T (fun i => ih i l h)
  | @use K _ n p q _ ih =>
    cases l with
    | nil => simp at h
    | cons b l =>
      simp only [List.length_cons,Nat.succ.injEq] at h
      cases b
      · exact .use (ih l h)
      · exact Ideal.record (p := fun _ => p l) (q := fun _ => q l) (Control.lift K W)
          (fun _ => ih l h)

theorem Ideal.implement (T : Ideal A B H n p q) (W : Channel D E F) :
    ∃ f g, Circuit A B W H n f g ∧ f (List.replicate n false) = p ∧
      g (List.replicate n false) = q := by
  induction T with
  | stop T n => exact ⟨_,_,.stop T n,rfl,rfl⟩
  | record T _ ih =>
    choose f g u v z using ih
    exact ⟨_,_,.record T u,by simp [v],by simp [z]⟩
  | use _ ih =>
    obtain ⟨f,g,u,v,z⟩ := ih
    exact ⟨_,_,.use u,by simp [List.replicate_succ,event,v],by simp [List.replicate_succ,event,z]⟩

theorem Ideal.extra (T : Ideal A B H n p q) (j : ℕ) : Ideal A B H (n+j) p q := by
  induction T with
  | stop T => exact .stop T _
  | record T _ ih => exact .record T ih
  | use _ ih => rw [Nat.succ_add];exact .use ih

theorem Ideal.zero (T : Ideal A B H n p q) (h : n = 0) (x : H) : p x+q x = ‖x‖^2 := by
  induction T with
  | stop T => exact (add_comm _ _).trans (Qubit.mass T x)
  | record T _ ih =>
    rw [branch,branch,← sum_add_distrib,← T.total x]
    exact sum_congr rfl fun j _ => ih j h _
  | use => contradiction

theorem Ideal.cost (T : Ideal A B H n p q) (x : H) :
    p x ∈ Icc (0:ℝ) (‖x‖^2) ∧ q x ∈ Icc (0:ℝ) (‖x‖^2) := by
  induction T with
  | stop T =>
    exact ⟨⟨sq_nonneg _,(Qubit.stop_effect T).1.le _⟩,⟨sq_nonneg _,(Qubit.stop_effect T).2.le _⟩⟩
  | record T _ ih =>
    exact ⟨⟨sum_nonneg fun i _ => (ih i _).1.1,
      (sum_le_sum fun i _ => (ih i _).1.2).trans_eq (T.total _)⟩,
      ⟨sum_nonneg fun i _ => (ih i _).2.1,
      (sum_le_sum fun i _ => (ih i _).2.2).trans_eq (T.total _)⟩⟩
  | use _ ih =>
    exact ⟨⟨sum_nonneg fun _ _ => (ih _).1.1,
      (sum_le_sum fun _ _ => (ih _).1.2).trans_eq (amplify_total A _)⟩,
      ⟨sum_nonneg fun _ _ => (ih _).2.1,
      (sum_le_sum fun _ _ => (ih _).2.2).trans_eq (amplify_total B _)⟩⟩

end Quantum.Hidden
