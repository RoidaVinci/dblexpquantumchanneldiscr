import Quantum.Adaptive.Height.DeviceLine
import Quantum.Memory.Sharing.SharingExtension
import Quantum.Memory.Cutoff.CutoffRate
import Quantum.Adaptive.Rates.CrossoverAdaptive

noncomputable section
open Finset Set Quantum.Individual Quantum.Sharing Quantum.Height
open scoped InnerProductSpace
namespace Quantum.General
variable {E F I J : Type} [Fintype I] [Fintype J]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- `true` means the most recent call still has a storage boundary to cross.
The Hilbert spaces are indices so successive rounds can change dimension. -/
inductive Tree (A : Channel I E F) (B : Channel J E F) (m : ℕ) :
    (H : Type) → [NormedAddCommGroup H] → [InnerProductSpace ℂ H] → [FiniteDimensional ℂ H] →
    ℕ → Bool → (H → ℝ) → (H → ℝ) → Prop where
  | stop {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
      (T : H →ₗᵢ[ℂ] Double H) (phase : Bool) :
      Tree A B m H 0 phase (fun x => ‖(T x).snd‖^2) (fun y => ‖(T y).fst‖^2)
  | memory {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
      [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]
      {n : ℕ} {f g : H → ℝ} {a b : G → ℝ} {L R K : Type} [Fintype L] [Fintype R] [Fintype K]
      (U : Diagonal L f) (V : Diagonal R g) (D : Extension K U V m a b)
      (cont : Tree A B m H n false f g) : Tree A B m G n true a b
  | record {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
      [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]
      {n : ℕ} {phase : Bool} {K : Type} [Fintype K] (T : K → G → H) (a b : K → H → ℝ)
      (norm : ∀ x, ∑ j, ‖T j x‖^2 = ‖x‖^2)
      (gram : ∀ x y, ∑ j, (⟪T j x,T j y⟫_ℂ).re = (⟪x,y⟫_ℂ).re)
      (cont : ∀ j, Tree A B m H n phase (a j) (b j)) :
      Tree A B m G n phase (fun x => ∑ j, a j (T j x)) (fun y => ∑ j, b j (T j y))
  | device {K : Type} [Fintype K] {n : ℕ} {p q : Ref K F → ℝ} (hp : Good p) (hq : Good q)
      (cont : Tree A B m (Ref K F) n true p q) :
      Tree A B m (Ref K E) (n+1) false (after A p) (after B q)

def risks (A : Channel I E F) (B : Channel J E F) (m n : ℕ) : Set ℝ := {r | ∃ (H : Type)
    (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : FiniteDimensional ℂ H)
    (f g : H → ℝ) (x : H), Tree A B m H n false f g ∧ ‖x‖ = 1 ∧ r = (f x+g x)/2}

def optimum (A : Channel I E F) (B : Channel J E F) (m n : ℕ) := sInf (risks A B m n)

def overlaps (A : Channel I E F) (B : Channel J E F) (m n : ℕ) : Set ℝ := {s | ∃ (H : Type)
    (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : FiniteDimensional ℂ H)
    (f g : H → ℝ) (x y : H), Tree A B m H n false f g ∧ Qubit.Pair s x y ∧ f x = 0 ∧ g y = 0}

abbrev curve (A : Channel I E F) (B : Channel J E F) := gain (space A) (space B)
abbrev step (A : Channel I E F) (B : Channel J E F) (m : ℕ) := Cutoff.update (curve A B) m

structure Data (A : Channel I E F) (B : Channel J E F) (C : ℝ) : Prop where
  exclude : LinearMap.id ∉ crossSpan (space A) (space B)
  pos : 0 < C
  left : Controlled A C
  right : Controlled B C

variable {A : Channel I E F} {B : Channel J E F} {C : ℝ} {m n : ℕ}

theorem data (e : LinearMap.id ∉ crossSpan (space A) (space B)) : ∃ C : ℝ, Data A B C := by
  obtain ⟨a,p,h⟩ := controlled A
  obtain ⟨b,q,k⟩ := controlled B
  exact ⟨a+b,e,add_pos p q,h.weaken (by linarith),k.weaken (by linarith)⟩

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

theorem Tree.nonneg {f g : H → ℝ} (tree : Tree A B m H n false f g) (x : H) :
    0 ≤ f x ∧ 0 ≤ g x := by
  generalize ph : false = phase at tree
  induction tree with
  | stop T => exact ⟨sq_nonneg _,sq_nonneg _⟩
  | memory => contradiction
  | record T a b norm gram cont ih =>
    exact ⟨sum_nonneg fun j _ => (ih j _ ph).1,sum_nonneg fun j _ => (ih j _ ph).2⟩
  | device hp hq => exact ⟨(after_good A hp).nn x,(after_good B hq).nn x⟩

theorem bounded (A : Channel I E F) (B : Channel J E F) (m n : ℕ) : 0 ∈ lowerBounds (risks A B m n) := by
  rintro r ⟨H,_,_,_,f,g,x,tree,_,rfl⟩
  exact div_nonneg (add_nonneg (tree.nonneg x).1 (tree.nonneg x).2) (by norm_num)

end Quantum.General
