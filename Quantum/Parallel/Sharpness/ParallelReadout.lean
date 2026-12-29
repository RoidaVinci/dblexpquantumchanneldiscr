import Quantum.Parallel.Sharpness.ParallelCoordinates

noncomputable section
open Finset Quantum.FilterPower
open Quantum.Sharing (leftMap rightMap)
namespace Quantum.Parallel.Measurement
variable {h n d : ℕ}

abbrev Record (h n : ℕ) := Fin n → Option (Letter h)
def report (s : Word h n) : Record h n := fun k => some (s k)
def common (d : ℕ) (s : Word h n) : Fin n → Letter h ⊕ Fin d := fun k => .inl (s k)

lemma report_inj : Function.Injective (report (h := h) (n := n)) := by
  intro a b e
  exact funext fun k => Option.some.inj (congrFun e k)

lemma common_inj : Function.Injective (common (h := h) (n := n) d) := by
  intro a b e
  exact funext fun k => Sum.inl.inj (congrFun e k)

def accept (l : Record h n) := ∃ s : Word h n, l = report s ∧ weight s % 2 = 0

lemma accept_report (s : Word h n) : accept (report s) ↔ weight s % 2 = 0 := by
  constructor
  · rintro ⟨t,e,w⟩
    rw [report_inj e];exact w
  · exact fun w => ⟨s,rfl,w⟩

lemma left_entry (i j : Letter h) (l : Option (Letter h)) :
    rowEntry ((first h).A i) l j = if l = some i then (if i = j then 1 else 0) else 0 := by
  simp [rowEntry,EuclideanSpace.basisFun_apply]

lemma right_entry (D : Remainder h d) (i : Letter h ⊕ Fin d) (j l : Letter h) :
    rowEntry ((second D).A i) (some l) j =
      if i = .inl l then (row (standard h) l j:ℂ) else 0 := by
  have eq : EuclideanSpace.basisFun (Letter h) ℂ j = basis j := by
    ext k;simp [EuclideanSpace.basisFun_apply]
  cases i with
  | inl i => by_cases u : i = l <;> simp [u,Ne.symm,rowEntry,eq]
  | inr i => simp [rowEntry]

def entry {I : Type} (A : I → Op (Letter h) (Option (Letter h))) (x : Word h n → ℝ)
    (i : Fin n → I) (l : Record h n) :=
  branches A n (input x) ((unpack I n).symm i) ((),(unpack _ n).symm l)

lemma entry_word {I : Type} (A : I → Op (Letter h) (Option (Letter h))) (x : Word h n → ℝ)
    (i : Fin n → I) (l : Record h n) :
    entry A x i l = ∑ j : Word h n, (∏ k, rowEntry (A (i k)) (l k) (j k)) * (x j:ℂ) := by
  rw [entry,amplitude_word]
  have e : unpack (Option (Letter h)) n ((unpack (Option (Letter h)) n).symm l) = l :=
    (unpack (Option (Letter h)) n).apply_symm_apply l
  apply sum_congr rfl
  intro j _
  apply congrArg (fun z : ℂ => z * (x j:ℂ))
  apply prod_congr rfl
  intro k _
  exact congrArg₂ (fun b c => rowEntry (A b) c (j k))
    (congrFun ((unpack I n).apply_symm_apply i) k) (congrFun e k)

lemma entry_left (x : Word h n → ℝ) (i : Word h n) (l : Record h n) :
    entry (first h).A x i l = if l = report i then (x i:ℂ) else 0 := by
  rw [entry_word]
  simp only [left_entry,Fintype.prod_ite_zero,← funext_iff,prod_const_one]
  unfold report
  by_cases u : l = fun k => some (i k) <;> simp [u,ite_mul]

lemma entry_right (D : Remainder h d) (x : Word h n → ℝ) (i : Fin n → Letter h ⊕ Fin d)
    (s : Word h n) : entry (second D).A x i (report s) =
      if i = common d s then (applyRows (standard h) x s:ℂ) else 0 := by
  rw [entry_word]
  have f : (∀ k, i k = Sum.inl (s k)) ↔ i = common d s := funext_iff.symm
  simp only [report,right_entry,Fintype.prod_ite_zero,f]
  by_cases u : i = common d s <;> simp [u,applyRows,kernel,Complex.ofReal_sum,Complex.ofReal_prod]

open scoped Classical in
def decision (h n : ℕ) : Readout Unit (Option (Letter h)) n := readout accept

open scoped Classical in
theorem left_cost (x : Word h n → ℝ) :
    FilterPower.loss (first h).A n (input x) (rightMap (decision h n)) = firstError x := by
  unfold FilterPower.loss firstError
  rw [← (unpack (Letter h) n).symm.sum_comp]
  apply sum_congr rfl
  intro i _
  let z := branches (first h).A n (input x) ((unpack (Letter h) n).symm i)
  change ‖select (fun w => ¬ accept (unpack _ n w.2)) z‖^2 = _
  rw [select_cost (fun l => ¬ accept l)]
  change (∑ j : Record h n, if ¬ accept j then ‖entry (first h).A x i j‖^2 else 0) = _
  rw [sum_eq_single_of_mem (report i) (mem_univ _)]
  · by_cases e : weight i % 2 = 0 <;> simp [accept_report,entry_left,sq_abs,e]
  · intro l _ ne; simp [entry_left,ne]

open scoped Classical in
theorem right_cost (D : Remainder h d) (x : Word h n → ℝ) :
    FilterPower.loss (second D).A n (input x) (leftMap (decision h n)) = secondError (standard h) x := by
  let g := fun (i : Fin n → Letter h ⊕ Fin d) (l : Record h n) =>
    if accept l then ‖entry (second D).A x i l‖^2 else 0
  have e : FilterPower.loss (second D).A n (input x) (leftMap (decision h n)) =
      ∑ i, ∑ l, g i l := by
    rw [FilterPower.loss,← (unpack (Letter h ⊕ Fin d) n).symm.sum_comp]
    exact sum_congr rfl fun i _ => select_cost accept _
  rw [e,sum_comm,secondError]
  symm
  apply Fintype.sum_of_injective report report_inj
  · intro l hl
    have u : ¬ accept l := fun ⟨s,e,_⟩ => hl ⟨s,e.symm⟩
    simp [g,u]
  · intro s
    rw [sum_eq_single_of_mem (common d s) (mem_univ _)]
    · simp [g,accept_report,entry_right,sq_abs]
    · intro i _ ne; simp [g,entry_right,ne]

theorem implemented (D : Remainder h d) (x : Word h n → ℝ) (u : ∑ s, (x s)^2 = 1) :
    Parallel.risk (standard h) x ∈ FilterPower.risks (first h).A (second D).A n := by
  refine ⟨Unit,inferInstance,inferInstance,input x,decision h n,input_norm x u,?_⟩
  rw [FilterPower.risk,left_cost,right_cost,Parallel.risk]

end Quantum.Parallel.Measurement
