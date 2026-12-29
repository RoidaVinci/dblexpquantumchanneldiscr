import Quantum.Memory.Sharing.Sharing

noncomputable section
open Finset
open scoped ComplexConjugate
namespace Quantum.Capacity

variable {A B C D E : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E]

/-- Matrix elements on matrix units in the input and output bases. -/
abbrev Kernel (A B : Type) := A → A → B → B → ℂ

open Classical in
def tracePreserving (K : Kernel A B) : Prop := ∀ i j, ∑ b, K i j b b = if i = j then 1 else 0

def kraus (W : A → B → E → ℂ) : Kernel A B :=
  fun i j b c => ∑ e, W i b e * conj (W j c e)

def cp (K : Kernel A B) := ∃ (E : Type) (_ : Fintype E) (W : A → B → E → ℂ), K = kraus W

def channel (K : Kernel A B) := cp K ∧ tracePreserving K

def first (K : Kernel A (B × C)) : Kernel A B := fun i j a b => ∑ c, K i j (a,c) (b,c)
def second (K : Kernel A (B × C)) : Kernel A C := fun i j a b => ∑ c, K i j (c,a) (c,b)

def DoubleOutput (K : Kernel A B) :=
  ∃ L : Kernel A (B × B), channel L ∧ first L = K ∧ second L = K

/-- Squared entanglement fidelity for the maximally entangled input. -/
def fidelity (K : Kernel A A) := (∑ i, ∑ j, K i j i j).re / (Fintype.card A : ℝ)^2

open Classical in
def wt (i j : A) : ℝ := 1 + if i = j then 1 else 0

omit [Fintype A] in
lemma wt_pos (i j : A) : 0 < wt i j := by unfold wt; split <;> norm_num

lemma weighted_trace (z : A → ℂ) (j : A) :
    ‖∑ i, z i‖^2 ≤ ((Fintype.card A:ℝ)+1)*∑ i, ‖z i‖^2 / wt i j := by
  have e := sq_sum_div_le_sum_sq_div univ (fun i => ‖z i‖) (fun i _ => wt_pos i j)
  have w : ∑ i, wt i j = (Fintype.card A:ℝ)+1 := by
    classical
    simp [wt,sum_add_distrib]
  rw [w, div_le_iff₀ (by positivity),mul_comm _ ((Fintype.card A:ℝ)+1)] at e
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le univ z) 2).trans e

lemma weight_pair (v : A → A → ℂ) (i : A) :
    (∑ j, ‖v i j‖^2 / wt i j) + (∑ j, ‖v j i‖^2 / wt i j) ≤ ∑ j, ∑ k, ‖v j k‖^2 := by
  classical
  have ex : ∑ j, ∑ k, (if j=i then ‖v i k‖^2/wt i k else 0) = ∑ k, ‖v i k‖^2/wt i k := by
    rw [sum_comm]; simp
  have ey : ∑ j, ∑ k, (if k=i then ‖v j i‖^2/wt i j else 0) = ∑ j, ‖v j i‖^2/wt i j := by simp
  rw [← ex,← ey,← sum_add_distrib]
  apply sum_le_sum
  intro j _
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro k _
  by_cases x : j = i
  · subst j
    by_cases y : k = i
    · subst k; simp [wt]; linarith
    · simp [wt,y,Ne.symm y]
  · by_cases y : k = i
    · simp [wt,x,y,Ne.symm x]
    · simp [x,y]

/-- The two maximally entangled projections have sum bounded by 1+1/d.
The amplitudes may be arbitrarily correlated across both receivers. -/
theorem two_projections (v : A → A → A → ℂ) :
    (∑ j, ‖∑ i, v i i j‖^2) + (∑ j, ‖∑ i, v i j i‖^2) ≤
    ((Fintype.card A:ℝ)+1)*∑ i, ∑ j, ∑ k, ‖v i j k‖^2 := by
  have a := sum_le_sum (s := univ) fun j _ => weighted_trace (fun i => v i i j) j
  have b := sum_le_sum (s := univ) fun j _ => weighted_trace (fun i => v i j i) j
  rw [← mul_sum,sum_comm] at a b
  refine (add_le_add a b).trans ?_
  rw [← mul_add,← sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => weight_pair (v i) i) (by positivity)

lemma trace_sum (z : A → E → ℂ) :
    (∑ i, ∑ j, ∑ e, z i e * conj (z j e)).re = ∑ e, ‖∑ i, z i e‖^2 := by
  have h (i) : ∑ j, ∑ e, z i e * conj (z j e) = ∑ e, ∑ j, z i e * conj (z j e) := sum_comm
  simp_rw [h]
  rw [sum_comm,Complex.re_sum]
  apply sum_congr rfl
  intro e _
  simp only [← mul_sum,← sum_mul,← map_sum,Complex.mul_conj,Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

omit [Fintype A] in
lemma kraus_norm (W : A → B → E → ℂ) (h : tracePreserving (kraus W)) (i : A) :
    ∑ j, ∑ e, ‖W i j e‖^2 = 1 := by
  have a := congrArg Complex.re (h i i)
  rw [if_pos rfl] at a
  simpa only [kraus,Complex.re_sum,Complex.mul_conj,Complex.ofReal_re,
    Complex.normSq_eq_norm_sq, Complex.one_re] using a

lemma projections_sum (W : A → (A × A) → E → ℂ) (h : tracePreserving (kraus W)) :
    (∑ i, ∑ j, first (kraus W) i j i j).re + (∑ i, ∑ j, second (kraus W) i j i j).re ≤
    ((Fintype.card A:ℝ)+1)*Fintype.card A := by
  have z := sum_le_sum (s := univ) fun e _ => two_projections (fun i j k => W i (j,k) e)
  rw [sum_add_distrib,← mul_sum] at z
  have a := trace_sum (fun (i : A) (v : A × E) => W i (i,v.1) v.2)
  have b := trace_sum (fun (i : A) (v : A × E) => W i (v.1,i) v.2)
  simp only [Fintype.sum_prod_type] at a b
  unfold first second kraus
  rw [a,b]
  rw [sum_comm (s := (univ : Finset E)),sum_comm (s := (univ : Finset E))] at z
  refine z.trans ?_
  have w (i : A) : ∑ j, ∑ k, ∑ e, ‖W i (j,k) e‖^2 = 1 := by
    simpa [Fintype.sum_prod_type] using kraus_norm W h i
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [sum_comm]
  have l (i : A) : ∑ e, ∑ j, ∑ k, ‖W i (j,k) e‖^2 = 1 := by
    rw [sum_comm,← w i]
    exact sum_congr rfl (fun _ _ => sum_comm)
  simp [l]

theorem no_cloning {K : Kernel A A} (h : DoubleOutput K) (hd : 0 < Fintype.card A) :
    fidelity K ≤ ((Fintype.card A:ℝ)+1)/(2*Fintype.card A) := by
  obtain ⟨L,⟨⟨E,_,W,rfl⟩,w⟩,a,b⟩ := h
  have q := projections_sum W w
  rw [a,b] at q
  unfold fidelity
  field_simp
  linarith

theorem no_cloning_gap {K : Kernel A A} (h : DoubleOutput K) (hd : 2 ≤ Fintype.card A) :
    fidelity K ≤ 3/4 := by
  refine (no_cloning h (by omega)).trans ?_
  have p : (2:ℝ) ≤ Fintype.card A := by exact_mod_cast hd
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith

end Quantum.Capacity
