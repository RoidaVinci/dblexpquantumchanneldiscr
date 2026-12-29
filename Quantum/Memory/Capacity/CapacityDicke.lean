import Quantum.Memory.Capacity.CapacitySymmetric

noncomputable section
open Finset Quantum.Sharing
open scoped ComplexConjugate
namespace Quantum.Capacity

variable {m : ℕ}

def weightClass (r : Fin (m+1)) : Finset (Word Bool m) := univ.filter (fun i => label i = r)

def scale (r : Fin (m+1)) : ℂ := ↑(Real.sqrt ((weightClass r).card : ℝ))

lemma scale_sq (r : Fin (m+1)) : scale r ^ 2 = ((weightClass r).card : ℂ) := by
  unfold scale
  exact_mod_cast Real.sq_sqrt (show 0 ≤ ((weightClass r).card : ℝ) by positivity)

lemma scale_ne (r : Fin (m+1)) : scale r ≠ 0 := by
  have p : 0 < (weightClass r).card := card_pos.mpr ⟨rep r, by simp [weightClass,label_rep]⟩
  unfold scale
  exact_mod_cast (Real.sqrt_pos.mpr (by exact_mod_cast p : 0 < ((weightClass r).card : ℝ))).ne'

/-- Orthonormal embedding of the Dicke input basis, one column for each Hamming weight. -/
def dicke (r : Fin (m+1)) (w : Word Bool m) : ℂ := if label w = r then (scale r)⁻¹ else 0

theorem dicke_gram (r s : Fin (m+1)) :
    ∑ w, dicke r w * conj (dicke s w) = if r = s then 1 else 0 := by
  by_cases e : r = s
  · subst s
    have h : conj (scale r) = scale r := Complex.conj_ofReal _
    have z : ∑ w, dicke r w * conj (dicke r w) = ∑ _w ∈ weightClass r, (scale r ^ 2)⁻¹ := by
      rw [weightClass,sum_filter]
      apply sum_congr rfl
      intro w _
      by_cases u : label w = r <;> simp [dicke,u,h,pow_two]
    rw [z, sum_const,nsmul_eq_mul,← scale_sq, mul_inv_cancel₀ (pow_ne_zero 2 (scale_ne r)),if_pos rfl]
  · rw [if_neg e]
    apply sum_eq_zero
    intro w _
    by_cases a : label w = r
    · simp [dicke,a,e]
    · simp [dicke,a]

def coordinates (z : Word Bool m → ℂ) (r : Fin (m+1)) : ℂ := scale r * z (rep r)

theorem dicke_expand {z : Word Bool m → ℂ} (hz : z ∈ symmetric m) (w : Word Bool m) :
    ∑ r, coordinates z r * dicke r w = z w := by
  simp only [dicke,mul_ite,mul_zero,sum_ite_eq,mem_univ,ite_true,coordinates]
  rw [hz (rep (label w)) w (congrArg Fin.val (label_rep (label w))),
    mul_comm (scale _),mul_assoc,mul_inv_cancel₀ (scale_ne _),mul_one]

def dickeJoint (m : ℕ) : Kernel (Fin (m+1)) (Word Bool m) :=
  kraus (fun i w (_ : Unit) => dicke i w)

theorem dicke_channel (m : ℕ) : channel (dickeJoint m) := by
  refine ⟨⟨Unit, inferInstance, fun i w _ => dicke i w, rfl⟩, ?_⟩
  intro i j
  by_cases e : i = j <;> simpa [dickeJoint,kraus,e] using dicke_gram i j

end Quantum.Capacity
