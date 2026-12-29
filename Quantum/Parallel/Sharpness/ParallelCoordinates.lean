import Quantum.Parallel.Sharpness.ParallelChannel

noncomputable section
open Finset Quantum.FilterPower
namespace Quantum.Parallel.Measurement
variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]

def unpack (I : Type) : (n : ℕ) → Sharing.Word I n ≃ (Fin n → I)
  | 0 => { toFun := fun _ => Fin.elim0, invFun := fun _ => (), left_inv := fun _ => rfl,
           right_inv := fun _ => by funext i; exact Fin.elim0 i }
  | n+1 => (Equiv.prodCongr (Equiv.refl I) (unpack I n)).trans (Fin.consEquiv (fun _ => I))

omit [Fintype I] [Fintype J] [Fintype L] in
lemma tensor_word (a : I × L → J → ℂ) (n : ℕ) (i : Sharing.Word I n)
    (l : Sharing.Word L n) (j : Sharing.Word J n) :
    Sharing.tensor a n (interleave I L n (i,l)) j =
      ∏ k, a (unpack I n i k,unpack L n l k) (unpack J n j k) := by
  induction n with
  | zero => simp [Sharing.tensor]
  | succ n ih =>
    obtain ⟨i,is⟩ := (i : I × Sharing.Word I n)
    obtain ⟨l,ls⟩ := (l : L × Sharing.Word L n)
    obtain ⟨j,js⟩ := (j : J × Sharing.Word J n)
    rw [Fin.prod_univ_succ]
    change a (i,l) j * Sharing.tensor a n (interleave I L n (is,ls)) js = _
    rw [ih]
    change _ = a (i,l) j * ∏ k : Fin n, a
      (Fin.cons (α := fun _ => I) i (unpack I n is) k.succ,
       Fin.cons (α := fun _ => L) l (unpack L n ls) k.succ)
      (Fin.cons (α := fun _ => J) j (unpack J n js) k.succ)
    simp only [Fin.cons_succ]

def input {n : ℕ} (x : (Fin n → J) → ℝ) (w : Unit × Sharing.Word J n) : ℂ := x (unpack J n w.2)

lemma input_norm {n : ℕ} (x : (Fin n → J) → ℝ) (u : ∑ w, (x w)^2 = 1) : len (input x) = 1 := by
  apply (sq_eq_sq₀ (len_nn _) zero_le_one).mp
  rw [len_sq,Fintype.sum_prod_type,one_pow]
  simpa [input,sq_abs] using ((unpack J n).sum_comp (fun w => (x w)^2)).trans u

omit [Fintype I] in
theorem amplitude_word (A : I → Op J L) {n : ℕ} (x : (Fin n → J) → ℝ)
    (i : Sharing.Word I n) (l : Sharing.Word L n) :
    branches A n (input x) i ((),l) = ∑ j : Fin n → J,
      (∏ k, rowEntry (A (unpack I n i k)) (unpack L n l k) (j k)) * (x j:ℂ) := by
  change joint (uncurryOp A) n (input x) ((),interleave I L n (i,l)) = _
  rw [joint_row,Sharing.applyM,← (unpack J n).sum_comp]
  exact sum_congr rfl fun j _ => by rw [tensor_word]; rfl

def select {ι : Type} [Fintype ι] (f : ι → Prop) [DecidablePred f] :
    State ι →ₗ[ℂ] State ι where
  toFun x := state (fun i => if f i then x i else 0)
  map_add' := by intros;ext i;by_cases h : f i <;> simp [h,state]
  map_smul' := by intros;ext i;by_cases h : f i <;> simp [h,state]

def readout {n : ℕ} (f : (Fin n → L) → Prop) [DecidablePred f] : Readout Unit L n where
  toFun x := both (select (fun z => f (unpack L n z.2)) x)
    (select (fun z => ¬ f (unpack L n z.2)) x)
  map_add' := by intros;apply WithLp.ofLp_injective 2;simp [both]
  map_smul' := by intros;apply WithLp.ofLp_injective 2;simp [both]
  norm_map' := by
    intro x
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖both (select (fun z => f (unpack L n z.2)) x)
      (select (fun z => ¬ f (unpack L n z.2)) x)‖^2 = ‖x‖^2
    rw [both_norm,PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,
      ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    by_cases h : f (unpack L n i.2) <;> simp [h,select,state]

omit [Fintype J] in
theorem select_cost {n : ℕ} (f : (Fin n → L) → Prop) [DecidablePred f]
    (x : State (Unit × Sharing.Word L n)) :
    ‖select (fun z => f (unpack L n z.2)) x‖^2 =
      ∑ j : Fin n → L, if f j then ‖x ((),(unpack L n).symm j)‖^2 else 0 := by
  rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_prod_type,← (unpack L n).sum_comp]
  simp [select,state,apply_ite]

end Quantum.Parallel.Measurement
