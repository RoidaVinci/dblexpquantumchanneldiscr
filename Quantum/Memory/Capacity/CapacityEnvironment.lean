import Quantum.Memory.Capacity.CapacityDiscard

noncomputable section
open Finset Quantum.Sharing
namespace Quantum.Capacity

variable {A B C D E : Type}

open Classical in
def identity (A : Type) : Kernel A A := kraus (fun i j (_ : Unit) => if i = j then 1 else 0)

theorem identity_channel (A : Type) [Fintype A] : channel (identity A) := by
  classical
  refine ⟨⟨Unit, inferInstance, fun i j _ => if i = j then 1 else 0, rfl⟩, ?_⟩
  intro i j
  by_cases e : i=j <;> simp [identity,kraus,e]

theorem compose_identity [Fintype B] (M : Kernel A B) : compose M (identity B) = M := by
  classical
  funext i j x y
  simp [compose,identity,kraus,mul_ite]

theorem compose_assoc [Fintype B] [Fintype C] (M : Kernel A B) (N : Kernel B C) (P : Kernel C D) :
    compose (compose M N) P = compose M (compose N P) := by
  funext i j x y
  simp only [compose,sum_mul,mul_sum,mul_assoc]
  exact swap_pairs _

theorem compose_first [Fintype B] [Fintype C] [Fintype D] (M : Kernel A B) (L : Kernel B (C × D)) :
    compose M (first L) = first (compose M L) := by
  funext i j x y
  unfold compose first
  rw [move_sum]
  simp only [mul_sum]

def environment [Fintype B] (W : A → B → E → ℂ) : Kernel A E :=
  kraus (fun i e b => W i b e)

theorem environment_channel [Fintype B] [Fintype E] {W : A → B → E → ℂ}
    (h : channel (kraus W)) : channel (environment W) := by
  refine ⟨⟨B, inferInstance, fun i e b => W i b e, rfl⟩, ?_⟩
  intro i j
  unfold environment kraus
  rw [sum_comm]
  exact h.2 i j

/-- The receiver's channel is a postprocessing of a complementary channel. -/
def Antidegradable [Fintype B] (K : Kernel A B) :=
  channel K ∧ ∃ (E : Type) (_ : Fintype E) (W : A → B → E → ℂ) (R : Kernel E B),
    K = kraus W ∧ channel R ∧ compose (environment W) R = K

theorem DoubleOutput.antidegradable [Fintype B] {K : Kernel A B} (h : DoubleOutput K) :
    Antidegradable K := by
  refine ⟨h.channel, ?_⟩
  obtain ⟨L,⟨⟨E,_,U,rfl⟩,_⟩,a,b⟩ := h
  let W := fun (i : A) (x : B) (z : B × E) => U i (x,z.1) z.2
  refine ⟨B × E, inferInstance,W,first (identity (B × E)),?_,(identity_channel _).first,?_⟩
  · rw [← a]
    funext i j x y
    simp only [W,first,kraus,Fintype.sum_prod_type]
  · rw [compose_first,compose_identity,← b]
    funext i j x y
    unfold first second environment kraus
    exact sum_comm

theorem Shareable.antidegradable [Fintype B] {K : Kernel A B} {m : ℕ}
    (h : Shareable m K) (hm : 2 ≤ m) : Antidegradable K := (h.double hm).antidegradable

end Quantum.Capacity
