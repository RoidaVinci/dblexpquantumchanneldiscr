import Quantum.Memory.Capacity.CapacityEnvironment

noncomputable section
open Finset Quantum.Sharing Quantum.Capacity
open scoped ComplexConjugate
namespace Quantum.Physical

variable {A B C D : Type} {m : ℕ}

lemma compose_second [Fintype B] [Fintype C] (M : Kernel A B) (L : Kernel B (C × D)) :
    compose M (second L) = second (compose M L) := by
  funext i j x y
  unfold compose second
  rw [move_sum]
  simp only [mul_sum]

/-- Feeding the same input to a joint experiment and to its marginals. -/
theorem feed [Fintype B] [Fintype C] {M : Kernel B C} {L : Kernel B (Word C m)}
    (h : AllMarginals M m L) (P : Kernel A B) :
    AllMarginals (compose P M) m (compose P L) := by
  induction m with
  | zero => trivial
  | succ m ih =>
    change Kernel B (C × Word C m) at L
    change first L = M ∧ AllMarginals M m (second L) at h
    change first (compose P L) = _ ∧ AllMarginals _ m (second (compose P L))
    rw [← compose_first,← compose_second,h.1]
    exact ⟨rfl,ih h.2⟩

lemma uses_channel [Fintype B] {P : Kernel A B} (p : channel P) (m : ℕ) :
    channel (uses P m) := by
  induction m with
  | zero =>
    change channel (fun _ _ _ _ : Unit => (1:ℂ))
    exact unit_double.channel
  | succ m ih => exact p.parallel ih

lemma trace_right {Z : Type} [Fintype B] [Fintype C] [Fintype Z]
    (L : Kernel A (B × C)) (P : Kernel B D) {Q : Kernel C Z} (q : channel Q) :
    first (compose L (parallel P Q)) = compose (first L) P := by
  classical
  funext i j x y
  unfold first compose parallel
  rw [move_sum]
  simp [Fintype.sum_prod_type,← mul_sum,q.2 _ _,mul_ite,sum_mul]
  exact sum_congr rfl fun _ _ => sum_comm

lemma trace_left {Z : Type} [Fintype B] [Fintype C] [Fintype D]
    (L : Kernel A (B × C)) {P : Kernel B D} (p : channel P) (Q : Kernel C Z) :
    second (compose L (parallel P Q)) = compose (second L) Q := by
  classical
  funext i j x y
  unfold second compose parallel
  rw [move_sum]
  simp [Fintype.sum_prod_type,← mul_sum,← sum_mul,p.2 _ _,mul_ite,ite_mul]
  rw [move_sum]
  simp only [sum_mul]

/-- The same local postprocessing applied to every receiver preserves
equality of all marginals, without requiring permutation invariance. -/
theorem post [Fintype B] [Fintype C] {M : Kernel A B} {L : Kernel A (Word B m)}
    (h : AllMarginals M m L) {P : Kernel B C} (p : channel P) :
    AllMarginals (compose M P) m (compose L (uses P m)) := by
  induction m with
  | zero => trivial
  | succ m ih =>
    change Kernel A (B × Word B m) at L
    change first L = M ∧ AllMarginals M m (second L) at h
    change first (compose L (parallel P (uses P m))) = _ ∧
      AllMarginals _ m (second (compose L (parallel P (uses P m))))
    rw [trace_right L P (uses_channel p m),trace_left L p (uses P m),h.1]
    exact ⟨rfl,ih h.2⟩

theorem shareable_pre [Fintype A] [Fintype B] {M : Kernel A B} (h : Shareable m M)
    {P : Kernel C A} (p : channel P) : Shareable m (compose P M) := by
  obtain ⟨L,k,a⟩ := h
  exact ⟨compose P L,p.compose k,feed a P⟩

theorem shareable_post [Fintype B] [Fintype C] {M : Kernel A B} (h : Shareable m M)
    {P : Kernel B C} (p : channel P) : Shareable m (compose M P) := by
  obtain ⟨L,k,a⟩ := h
  exact ⟨compose L (uses P m),k.compose (uses_channel p m),post a p⟩

def cost [Fintype B] (a : B → ℝ) (L : Kernel A B) (i j : A) :=
  ∑ b, a b * (L i j b b).re

lemma cost_pair [Fintype B] [Fintype C] (a : B → ℝ) (b : C → ℝ)
    (L : Kernel A (B × C)) (i j : A) :
    cost (fun w : B × C => a w.1 + b w.2) L i j =
      cost a (first L) i j + cost b (second L) i j := by
  simp only [cost,Fintype.sum_prod_type,first,second,Complex.re_sum,add_mul,mul_sum,
    sum_add_distrib]
  exact congrArg (_ + ·) sum_comm

theorem all_cost [Fintype B] {M : Kernel A B} {L : Kernel A (Word B m)}
    (h : AllMarginals M m L) (a : B → ℝ) (i j : A) :
    cost (total a 0 m) L i j = (m:ℝ) * cost a M i j := by
  induction m with
  | zero => simp [cost,total]
  | succ m ih =>
    change Kernel A (B × Word B m) at L
    change first L = M ∧ AllMarginals M m (second L) at h
    change cost (fun w : B × Word B m => a w.1 - 0 + total a 0 m w.2) L i j = _
    simp only [sub_zero,cost_pair,h.1,ih h.2,Nat.cast_succ]
    ring

end Quantum.Physical
