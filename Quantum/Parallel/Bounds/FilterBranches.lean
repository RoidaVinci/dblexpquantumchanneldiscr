import Quantum.Parallel.Bounds.FilterMatrix

noncomputable section
open Finset Quantum.Height Quantum.Sharing Quantum.Qubit
namespace Quantum.FilterPower
variable {I J K L R : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L] [Fintype R]

def interleave (I L : Type) : (n : ℕ) → Word I n × Word L n ≃ Word (I × L) n
  | 0 => { toFun := fun _ => (), invFun := fun _ => ((),()),
           left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  | n+1 => (Equiv.prodProdProdComm I (Word I n) L (Word L n)).trans
    (Equiv.prodCongr (Equiv.refl _) (interleave I L n))

def split (n : ℕ) (x : K × Word (I × L) n → ℂ) (i : Word I n) : State (K × Word L n) :=
  state (fun k => x (k.1,interleave I L n (i,k.2)))

lemma split_mass (n : ℕ) (x : K × Word (I × L) n → ℂ) :
    ∑ i, ‖split n x i‖^2 = len x^2 := by
  rw [len_sq,Fintype.sum_prod_type]
  simp only [split,state,PiLp.norm_sq_eq_of_L2,Fintype.sum_prod_type]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  simpa only [Fintype.sum_prod_type] using (interleave I L n).sum_comp (fun z => ‖x (k,z)‖^2)

omit [Fintype I] [Fintype K] [Fintype L] in
lemma split_sub (n : ℕ) (x y : K × Word (I × L) n → ℂ) (i : Word I n) :
    split n (x-y) i = split n x i - split n y i := rfl

def uncurryOp (a : I → Op J L) (i : I × L) (j : J) := rowEntry (a i.1) i.2 j

def combination (c : R → I → ℂ) (a : I → Op J L) (r : R) := ∑ i, c r i • a i

omit [Fintype R] in
lemma combination_row (c : R → I → ℂ) (a : I → Op J L) (r : R) (l : L) (j : J) :
    uncurryOp (combination c a) (r,l) j = ∑ i, c r i * uncurryOp a (i,l) j := by
  let P := (PiLp.projₗ 2 (𝕜 := ℂ) (fun _ : L => ℂ) l)
  let x := EuclideanSpace.basisFun J ℂ j
  change P ((∑ i, c r i • a i) x) = _
  rw [LinearMap.sum_apply,map_sum]
  apply sum_congr rfl
  intro i _
  rw [LinearMap.smul_apply,map_smul]
  rfl

omit [Fintype R] in
lemma tensor_combination (c : R → I → ℂ) (a : I → Op J L) (n : ℕ)
    (r : Word R n) (l : Word L n) (j : Word J n) :
    tensor (uncurryOp (combination c a)) n (interleave R L n (r,l)) j =
    ∑ i, tensor c n r i * tensor (uncurryOp a) n (interleave I L n (i,l)) j := by
  induction n with
  | zero => change (1:ℂ) = ∑ _ : Unit, 1*1; simp
  | succ n ih =>
    obtain ⟨r,rs⟩ := (r : R × Word R n)
    obtain ⟨l,ls⟩ := (l : L × Word L n)
    obtain ⟨j,js⟩ := (j : J × Word J n)
    change uncurryOp (combination c a) (r,l) j *
      tensor (uncurryOp (combination c a)) n (interleave R L n (rs,ls)) js =
      ∑ z : I × Word I n, (c r z.1 * tensor c n rs z.2) *
        (uncurryOp a (z.1,l) j * tensor (uncurryOp a) n (interleave I L n (z.2,ls)) js)
    rw [combination_row,ih,sum_mul,Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro z _
    ring

variable [DecidableEq K]

def branches (a : I → Op J L) (n : ℕ) (x : K × Word J n → ℂ) :=
  split n (joint (uncurryOp a) n x)

omit [Fintype R] in
lemma branches_combination (c : R → I → ℂ) (a : I → Op J L) (n : ℕ)
    (x : K × Word J n → ℂ) (r : Word R n) :
    branches (combination c a) n x r = ∑ i, tensor c n r i • branches a n x i := by
  ext k
  let P := PiLp.projₗ 2 (𝕜 := ℂ) (fun _ : K × Word L n => ℂ) k
  change _ = P (∑ i, tensor c n r i • branches a n x i)
  rw [map_sum]
  simp only [map_smul,P,PiLp.projₗ_apply,branches,split,state,WithLp.ofLp_toLp,
    joint_row,applyM,tensor_combination,sum_mul,mul_sum,mul_assoc,smul_eq_mul]
  rw [sum_comm]

end Quantum.FilterPower
