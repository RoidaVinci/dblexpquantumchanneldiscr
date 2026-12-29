import Quantum.Spin.Detector.Reference
import Quantum.Spin.Batches.Experiment
import Quantum.Spin.Memory.Dephasing

/-! # Identifying the tensor coordinates of the physical detector -/

noncomputable section
open Real Finset Quantum.QutritDevice
namespace Quantum.Spin.Batch.Tensor
variable {b : ℕ} {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

def inputKet : Letter → Q
  | .c => ket 1 0 0
  | .b => ket 0 1 0
  | .a => ket 0 0 1

-- At a fixed letter and output qubit coordinate, exactly one input can contribute.
def source (l t : Bool) := if l then (if t then Letter.c else .a) else (if t then .b else .c)
def origin (j t : Result b) : Word b := fun i => source (j i) (t i)
def entry (p l t : Bool) (d : Letter) :=
  Phase.coeff t (letter balanced Device.basis p l (inputKet d))

lemma single_entry (p l t : Bool) (d : Letter) :
    entry p l t d = if d = source l t then
      (↑(if p then (1:ℝ) else sign d l):ℂ) * ↑(√(weight d l)) else 0 := by
  have c (l t : Bool) (d : Letter) (p : Bool) : entry p l t d =
      if l then (if t then Qutrit.half (inputKet d).fst.fst else (inputKet d).snd)
      else (if t then (inputKet d).fst.snd else sgn p (Qutrit.half (inputKet d).fst.fst)) := by
    cases l <;> cases t <;> rfl
  rw [c]
  cases p <;> cases l <;> cases t <;> cases d <;>
    simp [inputKet,ket,both,source,sgn,Qutrit.half,weight,sign]

def productEntry (p : Bool) (j t : Result b) (w : Word b) := ∏ i, entry p (j i) (t i) (w i)
def amplitude (p : Bool) (j : Result b) (w : Word b) : ℂ :=
  (if p then 1 else ↑(phase w j)) * ↑(√(mass w j))

theorem product_entry (p : Bool) (j t : Result b) (w : Word b) :
    productEntry p j t w = if w = origin j t then amplitude p j w else 0 := by
  by_cases h : w = origin j t
  · rw [if_pos h,productEntry,amplitude,mass,phase,Real.sqrt_prod _ (by
      intro i _;cases w i <;> cases j i <;> norm_num [weight])]
    have e (i : Fin b) : w i = source (j i) (t i) := congrFun h i
    simp only [single_entry,if_pos (e _),prod_mul_distrib]
    cases p <;> simp [Complex.ofReal_prod]
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    rw [if_neg h]
    exact prod_eq_zero (mem_univ i) ((single_entry _ _ _ _).trans (if_neg hi))

def physical (p : Bool) (j t : Result b) (x : Word b → G) :=
  ∑ w, productEntry p j t w • x w

lemma unique_tag (j : Result b) : Function.Injective (origin j) := by
  intro s t h;funext i
  have a : source (j i) (s i) = source (j i) (t i) := congrFun h i
  have e (l u v : Bool) : source l u = source l v → u = v := by
    cases l <;> cases u <;> cases v <;> simp [source]
  exact e _ _ _ a

theorem output_entry (p : Bool) (j t : Result b) (x : Word b → G) :
    physical p j t x = amplitude p j (origin j t) • x (origin j t) := by
  simp [physical,product_entry,ite_smul]

theorem surviving (j : Result b) (w : Word b) (h : mass w j ≠ 0) : ∃ t, origin j t = w := by
  refine ⟨fun i => if j i then decide (w i = .c) else decide (w i = .b),?_⟩
  funext i
  have a : weight (w i) (j i) ≠ 0 := fun e => h (prod_eq_zero (mem_univ i) e)
  have s (d : Letter) (l : Bool) (e : weight d l ≠ 0) :
      source l (if l then decide (d = .c) else decide (d = .b)) = d := by
    cases d <;> cases l <;> simp [weight,source] at e ⊢
  exact s _ _ a

theorem unsupported (j : Result b) (w : Word b) (h : ¬∃ t, origin j t = w) (x y : Word b → G) :
    (Lab.lout x y j) w = 0 ∧ (Lab.rout x y j) w = 0 := by
  have z : mass w j = 0 := by_contra fun a => h (surviving j w a)
  simp [Lab.lout,Lab.rout,Lab.vec,plus,minus,amp,z]

theorem laboratory (j t : Result b) (x y : Word b → G) :
    (1/2:ℂ) • (physical true j t (x+y) + physical false j t (x-y)) = (Lab.lout x y j) (origin j t) ∧
    (1/2:ℂ) • (physical true j t (x+y) - physical false j t (x-y)) = (Lab.rout x y j) (origin j t) := by
  simp only [output_entry,amplitude,if_true,Bool.false_eq_true,if_false,one_mul,Pi.add_apply,
    Pi.sub_apply,mul_smul]
  exact ⟨rfl,rfl⟩

end Quantum.Spin.Batch.Tensor
