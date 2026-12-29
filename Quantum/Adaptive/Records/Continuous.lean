import Quantum.Adaptive.Records.ContinuousRecord
import Quantum.Adaptive.General.GeneralRate
import Quantum.Adaptive.Exponential.Exponential

noncomputable section
open Set MeasureTheory Quantum.Individual Quantum.Sharing Quantum.Height
open scoped InnerProductSpace
namespace Quantum.General

variable {E F I J : Type} [Fintype I] [Fintype J]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- The general adaptive model with arbitrary measure spaces of refined
classical outcomes at any node. Each branch may have its own continuation.
Null sets at a node are irrelevant. -/
inductive MeasuredTree (A : Channel I E F) (B : Channel J E F) (m : ℕ) :
    (H : Type) → [NormedAddCommGroup H] → [InnerProductSpace ℂ H] → [FiniteDimensional ℂ H] →
    ℕ → Bool → (H → ℝ) → (H → ℝ) → Prop where
  | stop {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
      (T : H →ₗᵢ[ℂ] Double H) (phase : Bool) :
      MeasuredTree A B m H 0 phase (fun x => ‖(T x).snd‖^2) (fun y => ‖(T y).fst‖^2)
  | memory {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
      [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]
      {n : ℕ} {f g : H → ℝ} {a b : G → ℝ} {L R K : Type} [Fintype L] [Fintype R] [Fintype K]
      (U : Diagonal L f) (V : Diagonal R g) (D : Extension K U V m a b)
      (cont : MeasuredTree A B m H n false f g) : MeasuredTree A B m G n true a b
  | record {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
      [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]
      {n : ℕ} {phase : Bool} {K : Type} [Fintype K] (T : K → G → H) (a b : K → H → ℝ)
      (norm : ∀ x, ∑ j, ‖T j x‖^2 = ‖x‖^2)
      (gram : ∀ x y, ∑ j, (⟪T j x,T j y⟫_ℂ).re = (⟪x,y⟫_ℂ).re)
      (cont : ∀ j, MeasuredTree A B m H n phase (a j) (b j)) :
      MeasuredTree A B m G n phase (fun x => ∑ j, a j (T j x)) (fun y => ∑ j, b j (T j y))
  | integral {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
      [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]
      {n : ℕ} {phase : Bool} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
      {T : Ω → G →ₗ[ℂ] H} {a b : Ω → H → ℝ} (h : Instrument μ T a b)
      {S : Set Ω} (s : ∀ᵐ ω ∂μ, ω ∈ S)
      (cont : ∀ ω ∈ S, MeasuredTree A B m H n phase (a ω) (b ω)) :
      MeasuredTree A B m G n phase (fun x => ∫ ω, a ω (T ω x) ∂μ)
        (fun x => ∫ ω, b ω (T ω x) ∂μ)
  | device {K : Type} [Fintype K] {n : ℕ} {p q : Ref K F → ℝ} (hp : Good p) (hq : Good q)
      (cont : MeasuredTree A B m (Ref K F) n true p q) :
      MeasuredTree A B m (Ref K E) (n+1) false (after A p) (after B q)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  {A : Channel I E F} {B : Channel J E F} {m n : ℕ} {ph : Bool} {f g : H → ℝ}

theorem MeasuredTree.finite (t : MeasuredTree A B m H n ph f g) : Tree A B m H n ph f g := by
  induction t with
  | stop T phase => exact Tree.stop T phase
  | memory U V D _ ih => exact Tree.memory U V D ih
  | record T a b norm gram _ ih => exact Tree.record T a b norm gram ih
  | integral h s _ ih => exact Tree.integral_record h (s.mono ih)
  | device hp hq _ ih => exact Tree.device hp hq ih

theorem Tree.measured (t : Tree A B m H n ph f g) : MeasuredTree A B m H n ph f g := by
  induction t with
  | stop T phase => exact MeasuredTree.stop T phase
  | memory U V D _ ih => exact MeasuredTree.memory U V D ih
  | record T a b norm gram _ ih => exact MeasuredTree.record T a b norm gram ih
  | device hp hq _ ih => exact MeasuredTree.device hp hq ih

theorem measured_iff : MeasuredTree A B m H n ph f g ↔ Tree A B m H n ph f g :=
  ⟨MeasuredTree.finite,Tree.measured⟩

def measuredRisks (A : Channel I E F) (B : Channel J E F) (m n : ℕ) : Set ℝ := {r | ∃ (H : Type)
    (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : FiniteDimensional ℂ H)
    (f g : H → ℝ) (x : H), MeasuredTree A B m H n false f g ∧ ‖x‖ = 1 ∧ r = (f x+g x)/2}

def measuredOptimum (A : Channel I E F) (B : Channel J E F) (m n : ℕ) := sInf (measuredRisks A B m n)

def measuredOverlaps (A : Channel I E F) (B : Channel J E F) (m n : ℕ) : Set ℝ := {s | ∃ (H : Type)
    (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : FiniteDimensional ℂ H)
    (f g : H → ℝ) (x y : H), MeasuredTree A B m H n false f g ∧ Qubit.Pair s x y ∧ f x = 0 ∧ g y = 0}

theorem measured_risks (A : Channel I E F) (B : Channel J E F) (m n : ℕ) :
    measuredRisks A B m n = risks A B m n := by
  ext r
  simp only [measuredRisks,risks,Set.mem_ofPred_eq,measured_iff]

theorem measured_overlaps (A : Channel I E F) (B : Channel J E F) (m n : ℕ) :
    measuredOverlaps A B m n = overlaps A B m n := by
  ext r
  simp only [measuredOverlaps,overlaps,Set.mem_ofPred_eq,measured_iff]

theorem measured_optimum (A : Channel I E F) (B : Channel J E F) (m : ℕ) :
    measuredOptimum A B m = optimum A B m := by
  funext n
  rw [measuredOptimum,measured_risks,optimum]

end Quantum.General
