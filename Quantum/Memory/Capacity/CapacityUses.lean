import Quantum.Memory.Capacity.CapacityChannel

noncomputable section
open Finset Quantum.Sharing
namespace Quantum.Capacity

variable {A B C : Type} [Fintype B]

/-- Test each output marginal successively, tracing out that output before the next test. -/
def AllMarginals (K : Kernel A B) : (m : ℕ) → Kernel A (Word B m) → Prop
  | 0 => fun _ => True
  | m+1 => fun L : Kernel A (B × Word B m) => first L = K ∧ AllMarginals K m (second L)

def Shareable (m : ℕ) (K : Kernel A B) :=
  ∃ L : Kernel A (Word B m), channel L ∧ AllMarginals K m L

def firstTwo [Fintype C] (L : Kernel A (B × B × C)) : Kernel A (B × B) :=
  fun i j x y => ∑ c, L i j (x.1,x.2,c) (y.1,y.2,c)

theorem first_firstTwo [Fintype C] (L : Kernel A (B × B × C)) : first (firstTwo L) = first L := by
  funext i j x y
  simp only [first,firstTwo,Fintype.sum_prod_type]

theorem second_firstTwo [Fintype C] (L : Kernel A (B × B × C)) :
    second (firstTwo L) = first (second L) := by
  funext i j x y
  exact sum_comm

theorem channel.firstTwo [Fintype C] {L : Kernel A (B × B × C)} (h : channel L) :
    channel (firstTwo L) := by
  apply channel_of_first
  · obtain ⟨E, _, U, rfl⟩ := h.1
    refine ⟨C × E, inferInstance, fun i x z => U i (x.1,x.2,z.1) z.2, ?_⟩
    funext i j x y
    simp only [Capacity.firstTwo,kraus,Fintype.sum_prod_type]
  · rw [first_firstTwo]
    exact h.first

theorem Shareable.double {K : Kernel A B} {m : ℕ} (h : Shareable m K) (hm : 2 ≤ m) :
    DoubleOutput K := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' hm
  obtain ⟨L,t,a⟩ := h
  change Kernel A (B × B × Word B l) at L
  change channel L at t
  change first L = K ∧ first (second L) = K ∧ _ at a
  exact ⟨firstTwo L, t.firstTwo, (first_firstTwo L).trans a.1, (second_firstTwo L).trans a.2.1⟩

def uses (K : Kernel A B) : (n : ℕ) → Kernel (Word A n) (Word B n)
  | 0 => fun _ _ _ _ => 1
  | n+1 => parallel K (uses K n)

theorem unit_double : DoubleOutput (fun _ _ _ _ : Unit => (1 : ℂ)) := by
  let L : Kernel Unit (Unit × Unit) := kraus (fun _ _ (_ : Unit) => 1)
  refine ⟨L, ⟨⟨Unit, inferInstance, fun _ _ _ => 1, rfl⟩, ?_⟩, ?_, ?_⟩
  · intro i j
    simp [L,kraus]
  · funext i j x y
    simp [first,L,kraus]
  · funext i j x y
    simp [second,L,kraus]

theorem DoubleOutput.uses {K : Kernel A B} (h : DoubleOutput K) (n : ℕ) :
    DoubleOutput (uses K n) := by
  induction n with
  | zero => exact unit_double
  | succ n ih => exact h.parallel ih

theorem DoubleOutput.coded [Fintype A] [Fintype C] {K : Kernel A B} (h : DoubleOutput K)
    {n : ℕ} {P : Kernel C (Word A n)} {Q : Kernel (Word B n) C}
    (p : Capacity.channel P) (q : Capacity.channel Q) :
    DoubleOutput (compose (compose P (Capacity.uses K n)) Q) := ((h.uses n).encode p).decode q

end Quantum.Capacity
