import Quantum.Memory.Individual.Individual
import Quantum.Memory.Capacity.CapacityDiscard

noncomputable section
open Finset Quantum.Sharing Quantum.Capacity
open scoped InnerProductSpace ComplexConjugate Classical
namespace Quantum.Individual.Examples

abbrev V (A : Type) := EuclideanSpace ℂ A

def kernel {A B I : Type} [Fintype A] [DecidableEq A] [Fintype B] [Fintype I]
    (M : Channel I (V A) (V B)) :
    Kernel A B := kraus (fun i b k => (M.A k (PiLp.single 2 i 1)).ofLp b)

variable {m : ℕ}

def embed (m : ℕ) : V (Fin (m+1)) →ₗ[ℂ] V (Word Bool m) where
  toFun x := WithLp.toLp 2 (fun w => ∑ i, x.ofLp i * dicke i w)
  map_add' := by intro x y; apply PiLp.ext; intro i; simp [add_mul,sum_add_distrib]
  map_smul' := by intro c x; apply PiLp.ext; intro i; simp [mul_sum,mul_assoc]

lemma embed_inner (x y : V (Fin (m+1))) : ⟪embed m x,embed m y⟫_ℂ = ⟪x,y⟫_ℂ := by
  simp only [PiLp.inner_apply,RCLike.inner_apply,embed,LinearMap.coe_mk,AddHom.coe_mk,
    map_sum,map_mul,Capacity.expand]
  rw [move_sum]
  apply sum_congr rfl
  intro i _
  have eq (j) (w : Word Bool m) :
      y.ofLp i * dicke i w * (conj (x.ofLp j) * conj (dicke j w)) =
        y.ofLp i * conj (x.ofLp j) * (dicke i w * conj (dicke j w)) := by ring
  simp only [eq,← mul_sum,dicke_gram]
  simp [mul_ite]

lemma embed_norm (x : V (Fin (m+1))) : ‖embed m x‖^2 = ‖x‖^2 := by
  rw [norm_sq_eq_re_inner (𝕜:=ℂ),embed_inner,norm_sq_eq_re_inner (𝕜:=ℂ)]

def slice (w : Word Bool m) : V (Word Bool (m+1)) →ₗ[ℂ] V Bool where
  toFun x := WithLp.toLp 2 (fun i => x.ofLp (i,w))
  map_add' := by intro x y; rfl
  map_smul' := by intro c x; rfl

/-- Keep the first qubit of the symmetric power, tracing out the other m. -/
def symmetricMemory (m : ℕ) : Channel (Word Bool m) (V (Fin (m+2))) (V Bool) where
  A w := (slice w).comp (embed (m+1))
  total x := by
    rw [← embed_norm (m:=m+1) x]
    simp only [LinearMap.comp_apply,PiLp.norm_sq_eq_of_L2]
    rw [sum_comm]
    exact (Fintype.sum_prod_type (fun w : Bool × Word Bool m => ‖(embed (m+1) x).ofLp w‖^2)).symm

lemma embed_single (i : Fin (m+1)) (w : Word Bool m) :
    (embed m (PiLp.single 2 i 1)).ofLp w = dicke i w := by
  change ∑ j, (PiLp.single 2 i 1 : V (Fin (m+1))).ofLp j * dicke j w = _
  simp [PiLp.single_apply,ite_mul]

theorem symmetric_kernel (m : ℕ) : kernel (symmetricMemory m) = Capacity.discard m := by
  funext i j x y
  change (∑ w : Word Bool m, (embed (m+1) (PiLp.single 2 i 1)).ofLp (x,w) *
    conj ((embed (m+1) (PiLp.single 2 j 1)).ofLp (y,w))) = _
  simp only [Capacity.discard,first,dickeJoint,kraus,Fintype.sum_unique]
  apply sum_congr rfl
  intro w _
  exact congrArg₂ (· * ·) (embed_single (m:=m+1) i (x,w))
    (congrArg (starRingEnd ℂ) (embed_single (m:=m+1) j (y,w)))

theorem symmetric_shareable (m : ℕ) : Shareable (m+1) (kernel (symmetricMemory m)) := by
  rw [symmetric_kernel]; exact discard_shareable m

end Quantum.Individual.Examples
