import Quantum.Memory.Capacity.CapacityRate
import Quantum.Memory.Sharing.SharingExtension

noncomputable section
open Finset Quantum.Sharing
open scoped ComplexConjugate
namespace Quantum.Capacity

def ones : (m : ℕ) → Word Bool m → ℕ
  | 0 => fun _ => 0
  | m+1 => fun w : Bool × Word Bool m => ones m w.2 + w.1.toNat

lemma ones_le {m : ℕ} (w : Word Bool m) : ones m w ≤ m := by
  induction m with
  | zero => simp [ones]
  | succ m ih =>
    change Bool × Word Bool m at w
    obtain ⟨b,w⟩ := w
    have h := ih w
    cases b <;> simp [ones] <;> omega

lemma ones_onto (m r : ℕ) (hr : r ≤ m) : ∃ w, ones m w = r := by
  induction m generalizing r with
  | zero => exact ⟨(),hr.antisymm (Nat.zero_le _) |>.symm⟩
  | succ m ih =>
    cases r with
    | zero =>
      obtain ⟨w,h⟩ := ih 0 (Nat.zero_le _)
      exact ⟨(false,w),h⟩
    | succ r =>
      obtain ⟨w,h⟩ := ih r (by omega)
      exact ⟨(true,w),congrArg Nat.succ h⟩

def label {m : ℕ} (w : Word Bool m) : Fin (m+1) := ⟨ones m w, Nat.lt_succ_of_le (ones_le w)⟩

lemma label_onto (m : ℕ) (r : Fin (m+1)) : ∃ w : Word Bool m, label w = r := by
  obtain ⟨w,e⟩ := ones_onto m r.val (by omega)
  exact ⟨w, Fin.ext e⟩

def rep {m : ℕ} (r : Fin (m+1)) := Classical.choose (label_onto m r)

lemma label_rep {m : ℕ} (r : Fin (m+1)) : label (rep r) = r := Classical.choose_spec (label_onto m r)

/-- Symmetric amplitudes in the computational basis, constant on each Hamming weight. -/
def symmetric (m : ℕ) : Submodule ℂ (Word Bool m → ℂ) where
  carrier := {z | ∀ i j, ones m i = ones m j → z i = z j}
  zero_mem' := fun _ _ _ => rfl
  add_mem' := fun hx hy i j e => congrArg₂ (· + ·) (hx i j e) (hy i j e)
  smul_mem' := fun a _ hx i j e => congrArg (a • ·) (hx i j e)

def symmetricEquiv (m : ℕ) : (Fin (m+1) → ℂ) ≃ₗ[ℂ] symmetric m where
  toFun := fun z => ⟨fun w => z (label w),fun _ _ e => congrArg z (Fin.ext e)⟩
  invFun := fun z i => z.val (rep i)
  left_inv := by intro z; funext i; exact congrArg z (label_rep i)
  right_inv := by
    intro z
    apply Subtype.ext
    funext i
    exact z.property _ _ (congrArg Fin.val (label_rep (label i)))
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

theorem symmetric_dimension (m : ℕ) : Module.finrank ℂ (symmetric m) = m+1 := by
  rw [← (symmetricEquiv m).finrank_eq,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]

theorem binary_product (x : Bool → ℂ) (m : ℕ) (w : Word Bool m) :
    prodAmp x m w = (x true) ^ ones m w * (x false) ^ (m - ones m w) := by
  induction m with
  | zero => simp [prodAmp,ones]
  | succ m ih =>
    change Bool × Word Bool m at w
    obtain ⟨b,w⟩ := w
    have h := ones_le w
    cases b
    · simp only [prodAmp,ones,Bool.toNat_false,Nat.add_zero,ih,
        show m+1-ones m w = (m-ones m w)+1 by omega,pow_succ]
      ring
    · simp only [prodAmp,ones,Bool.toNat_true,ih,Nat.add_sub_add_right,pow_succ]
      ring

theorem product_symmetric (x : Bool → ℂ) (m : ℕ) : prodAmp x m ∈ symmetric m := by
  intro i j e
  rw [binary_product,binary_product,e]

theorem packet_symmetric {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A : OrthonormalBasis Bool ℂ E) (x y : E) (m : ℕ) (c d : ℂ) :
    packet A x y m c d ∈ symmetric m :=
  (symmetric m).add_mem ((symmetric m).smul_mem c (product_symmetric _ _))
    ((symmetric m).smul_mem d (product_symmetric _ _))

end Quantum.Capacity
