import Quantum.Memory.Capacity.Capacity

noncomputable section
open Finset
open scoped ComplexConjugate
namespace Quantum.Capacity

variable {A B C D : Type}

def compose [Fintype B] (M : Kernel A B) (N : Kernel B C) : Kernel A C :=
  fun i j x y => ∑ b, ∑ c, M i j b c * N b c x y

def parallel (M : Kernel A B) (N : Kernel C D) : Kernel (A × C) (B × D) :=
  fun i j x y => M i.1 j.1 x.1 y.1 * N i.2 j.2 x.2 y.2

lemma expand [Fintype A] [Fintype B] (f : A → ℂ) (g : B → ℂ) :
    (∑ i, f i) * (∑ j, g j) = ∑ i, ∑ j, f i * g j := by
  rw [sum_mul]
  simp only [mul_sum]

lemma swap_pairs [Fintype A] [Fintype B] [Fintype C] [Fintype D] (z : A → B → C → D → ℂ) :
    ∑ i, ∑ j, ∑ k, ∑ l, z i j k l = ∑ k, ∑ l, ∑ i, ∑ j, z i j k l := by
  have e := sum_comm (s := univ) (t := univ)
    (f := fun (u : A × B) (v : C × D) => z u.1 u.2 v.1 v.2)
  simpa only [Fintype.sum_prod_type] using e

lemma move_sum [Fintype A] [Fintype B] [Fintype C] (z : A → B → C → ℂ) :
    ∑ i, ∑ j, ∑ k, z i j k = ∑ j, ∑ k, ∑ i, z i j k := by
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem cp.compose [Fintype B] {M : Kernel A B} {N : Kernel B C} (h : cp M) (g : cp N) :
    cp (compose M N) := by
  obtain ⟨E, _, U, rfl⟩ := h
  obtain ⟨F, _, V, rfl⟩ := g
  refine ⟨E × F, inferInstance, fun i x z => ∑ b, U i b z.1 * V b x z.2, ?_⟩
  funext i j x y
  simp only [Capacity.compose,kraus,Fintype.sum_prod_type,map_sum,map_mul,expand]
  rw [swap_pairs]
  iterate 4 apply sum_congr rfl; intro _ _
  ring

theorem cp.parallel {M : Kernel A B} {N : Kernel C D} (h : cp M) (g : cp N) :
    cp (parallel M N) := by
  obtain ⟨E, _, U, rfl⟩ := h
  obtain ⟨F, _, V, rfl⟩ := g
  refine ⟨E × F, inferInstance, fun i x z => U i.1 x.1 z.1 * V i.2 x.2 z.2, ?_⟩
  funext i j x y
  simp only [Capacity.parallel,kraus,Fintype.sum_prod_type,map_mul,expand]
  iterate 2 apply sum_congr rfl; intro _ _
  ring

theorem cp.remap {M : Kernel A B} (h : cp M) (f : C → B) :
    cp (fun i j x y => M i j (f x) (f y)) := by
  obtain ⟨E, _, U, rfl⟩ := h
  exact ⟨E, inferInstance, fun i x e => U i (f x) e, rfl⟩

theorem channel.compose [Fintype B] [Fintype C] {M : Kernel A B} {N : Kernel B C}
    (h : channel M) (g : channel N) : channel (compose M N) := by
  classical
  refine ⟨h.1.compose g.1, ?_⟩
  intro i j
  unfold Capacity.compose
  rw [move_sum,← h.2 i j]
  simp [← mul_sum, g.2 _ _, mul_ite]

theorem channel.parallel [Fintype B] [Fintype D] {M : Kernel A B} {N : Kernel C D}
    (h : channel M) (g : channel N) : channel (parallel M N) := by
  classical
  refine ⟨h.1.parallel g.1, ?_⟩
  rintro ⟨i,j⟩ ⟨x,y⟩
  simp only [Capacity.parallel,Fintype.sum_prod_type,← expand,h.2 _ _,g.2 _ _]
  by_cases a : i = x <;> by_cases b : j = y <;> simp [a,b]

theorem channel.first [Fintype B] [Fintype C] {M : Kernel A (B × C)}
    (h : channel M) : channel (first M) := by
  obtain ⟨⟨E, _, U, rfl⟩,t⟩ := h
  constructor
  · refine ⟨C × E, inferInstance, fun i x z => U i (x,z.1) z.2, ?_⟩
    funext i j x y
    simp only [Capacity.first,kraus,Fintype.sum_prod_type]
  · intro i j
    simpa only [Capacity.first,Fintype.sum_prod_type] using t i j

theorem channel.second [Fintype B] [Fintype C] {M : Kernel A (B × C)}
    (h : channel M) : channel (second M) := by
  obtain ⟨⟨E, _, U, rfl⟩,t⟩ := h
  constructor
  · refine ⟨B × E, inferInstance, fun i x z => U i (z.1,x) z.2, ?_⟩
    funext i j x y
    simp only [Capacity.second,kraus,Fintype.sum_prod_type]
  · intro i j
    unfold Capacity.second
    rw [sum_comm]
    simpa only [Fintype.sum_prod_type] using t i j

theorem channel_of_first [Fintype B] [Fintype C] {M : Kernel A (B × C)}
    (h : cp M) (g : channel (first M)) : channel M := by
  refine ⟨h, ?_⟩
  intro i j
  simpa only [first,Fintype.sum_prod_type] using g.2 i j

theorem DoubleOutput.channel [Fintype B] {M : Kernel A B} (h : DoubleOutput M) : channel M := by
  obtain ⟨L, h, rfl, _⟩ := h
  exact h.first

theorem DoubleOutput.encode [Fintype A] [Fintype B] {M : Kernel A B} {P : Kernel C A}
    (h : DoubleOutput M) (g : Capacity.channel P) : DoubleOutput (compose P M) := by
  obtain ⟨L,t,a,b⟩ := h
  refine ⟨compose P L,g.compose t,?_,?_⟩
  · rw [← a]
    funext i j x y
    unfold first compose
    rw [move_sum]
    simp only [mul_sum]
  · rw [← b]
    funext i j x y
    unfold second compose
    rw [move_sum]
    simp only [mul_sum]

theorem first_decode [Fintype B] [Fintype C] (L : Kernel A (B × B)) {Q : Kernel B C}
    (g : channel Q) : first (compose L (parallel Q Q)) = compose (first L) Q := by
  classical
  funext i j x y
  unfold first compose parallel
  rw [move_sum]
  simp [Fintype.sum_prod_type, ← mul_sum, g.2 _ _, mul_ite, sum_mul]
  exact sum_congr rfl fun _ _ => sum_comm

theorem second_decode [Fintype B] [Fintype C] (L : Kernel A (B × B)) {Q : Kernel B C}
    (g : channel Q) : second (compose L (parallel Q Q)) = compose (second L) Q := by
  classical
  funext i j x y
  unfold second compose parallel
  rw [move_sum]
  simp [Fintype.sum_prod_type, ← mul_sum, ← sum_mul, g.2 _ _, mul_ite, ite_mul]
  rw [move_sum]
  simp only [sum_mul]

theorem DoubleOutput.decode [Fintype B] [Fintype C] {M : Kernel A B} {Q : Kernel B C}
    (h : DoubleOutput M) (g : Capacity.channel Q) : DoubleOutput (compose M Q) := by
  obtain ⟨L,t,a,b⟩ := h
  exact ⟨compose L (parallel Q Q), t.compose (g.parallel g), by rw [first_decode L g,a],
    by rw [second_decode L g,b]⟩

def regroup (z : (B × D) × (B × D)) : (B × B) × (D × D) :=
  ((z.1.1,z.2.1),(z.1.2,z.2.2))

theorem DoubleOutput.parallel [Fintype B] [Fintype D] {M : Kernel A B} {N : Kernel C D}
    (h : DoubleOutput M) (g : DoubleOutput N) : DoubleOutput (parallel M N) := by
  have tp := h.channel.parallel g.channel
  obtain ⟨L,t,a,b⟩ := h
  obtain ⟨J,u,c,d⟩ := g
  let R : Kernel (A × C) ((B × D) × (B × D)) :=
    fun i j x y => Capacity.parallel L J i j (regroup x) (regroup y)
  have e : first R = Capacity.parallel M N := by
    rw [← a, ← c]
    funext i j x y
    simp only [first, R, Capacity.parallel, regroup, Fintype.sum_prod_type, expand]
  refine ⟨R, channel_of_first ((t.1.parallel u.1).remap regroup) (e.symm ▸ tp), e, ?_⟩
  rw [← b, ← d]
  funext i j x y
  simp only [second, R, Capacity.parallel, regroup, Fintype.sum_prod_type, expand]

end Quantum.Capacity
