import Quantum.Parallel.Sharpness.ParallelHeight
import Quantum.Parallel.Bounds.ParallelBudget
import Quantum.Adaptive.General.GeneralRate

noncomputable section
open Finset Quantum.Individual Quantum.Height
open scoped InnerProductSpace
namespace Quantum.Parallel.Measurement
variable {h d : ℕ}

abbrev Letter (h : ℕ) := Fin (h+1)
abbrev Out (h : ℕ) := EuclideanSpace ℂ (Option (Letter h))

def rows (h : ℕ) : Vec h →ₗ[ℂ] Vec h where
  toFun x := WithLp.toLp 2 (mixed x)
  map_add' := by intro x y;ext i;simp [mixed,mul_add,sum_add_distrib]
  map_smul' := by intro c x;ext i;simp [mixed,mul_left_comm,mul_sum]

lemma small (x : Vec h) : ‖rows h x‖ ≤ ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  change ∑ i, ‖mixed x i‖^2 ≤ _
  calc
    _ ≤ ∑ i, ∑ j, row (standard h) i j * ‖x j‖^2 := by
      refine sum_le_sum fun i _ => ?_
      refine le_trans ?_ (weighted (row (standard h) i) (fun j => ‖x j‖)
        (entry_nonneg i) (row_sum i))
      apply pow_le_pow_left₀ (norm_nonneg _)
      refine (norm_sum_le _ _).trans ?_
      exact sum_le_sum fun j _ => by simp [abs_of_nonneg (entry_nonneg i j)]
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun j _ => ?_
      rw [← sum_mul]
      exact mul_le_of_le_one_left (sq_nonneg _) (col_sum j)

structure Remainder (h d : ℕ) where
  R : Vec h →ₗ[ℂ] EuclideanSpace ℂ (Fin d)
  total : ∀ x, (∑ i, ‖mixed x i‖^2) + ∑ j, ‖R x j‖^2 = ‖x‖^2

theorem completion (h : ℕ) : ∃ d : ℕ, Nonempty (Remainder h d) := by
  obtain ⟨d,T,a⟩ := Conversion.complete_contraction (rows h).toContinuousLinearMap small
  let R : Vec h →ₗ[ℂ] EuclideanSpace ℂ (Fin d) :=
    { toFun := fun x => (T x).snd
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  refine ⟨d,⟨R,fun x => ?_⟩⟩
  have z := WithLp.prod_norm_sq_eq_of_L2 (T x)
  rw [T.norm_map] at z
  have e : (T x).fst = rows h x := a x
  rw [e,PiLp.norm_sq_eq_of_L2 _ (rows h x),PiLp.norm_sq_eq_of_L2 _ (T x).snd] at z
  exact z.symm

def flag (j : Option (Letter h)) (f : Vec h →ₗ[ℂ] ℂ) : Vec h →ₗ[ℂ] Out h where
  toFun x := EuclideanSpace.single j (f x)
  map_add' := by intros;ext i;simp;split <;> simp_all
  map_smul' := by intros;ext i;simp

def coord {ι : Type} [Fintype ι] (i : ι) : EuclideanSpace ℂ ι →ₗ[ℂ] ℂ :=
  PiLp.projₗ 2 (𝕜 := ℂ) (fun _ : ι => ℂ) i

def first (h : ℕ) : Channel (Letter h) (Vec h) (Out h) where
  A i := flag (some i) (coord i)
  total x := by
    simp only [flag,LinearMap.coe_mk,AddHom.coe_mk,PiLp.norm_single]
    exact (PiLp.norm_sq_eq_of_L2 _ x).symm

def second (D : Remainder h d) : Channel (Letter h ⊕ Fin d) (Vec h) (Out h) where
  A := Sum.elim (fun i => flag (some i) ((coord i).comp (rows h)))
    (fun j => flag none ((coord j).comp D.R))
  total x := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl,Sum.elim_inr,flag,LinearMap.coe_mk,AddHom.coe_mk,
      PiLp.norm_single]
    exact D.total x

@[simp] lemma first_act (i : Letter h) (x : Vec h) :
    (first h).A i x = EuclideanSpace.single (some i) (x i) := rfl
@[simp] lemma second_act (D : Remainder h d) (i : Letter h) (x : Vec h) :
    (second D).A (.inl i) x = EuclideanSpace.single (some i) (mixed x i) := rfl
@[simp] lemma extra_act (D : Remainder h d) (i : Fin d) (x : Vec h) :
    (second D).A (.inr i) x = EuclideanSpace.single none (D.R x i) := rfl

end Quantum.Parallel.Measurement
