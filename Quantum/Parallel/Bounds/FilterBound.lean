import Quantum.Parallel.Bounds.FilterPower
import Quantum.Examples.FlagDetector.Test

noncomputable section
open Finset Quantum.Sharing Quantum.Qubit Real
namespace Quantum.FilterPower
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

def ident (I : Type) [DecidableEq I] (i j : I) : ℂ := if i = j then 1 else 0

lemma identity [DecidableEq I] (x : I → ℂ) : applyM (ident I) x = x := by
  ext i; simp [applyM,ident]

def Lower (A : I → J → ℂ) (M : ℝ) := ∀ x, len x ≤ M*len (applyM A x)

lemma Lower.product {L : Type} [Fintype L] {A : I → J → ℂ} {B : K → L → ℂ} {M N : ℝ}
    (a : Lower A M) (b : Lower B N) (p : 0 ≤ M) (q : 0 ≤ N) : Lower (kron A B) (M*N) := by
  intro x
  let y := fun z : I × L => applyM A (fun j => x (j,z.2)) z.1
  have e : len x ≤ M*len y := by
    apply (sq_le_sq₀ (len_nn _) (mul_nonneg p (len_nn _))).mp
    rw [cols,mul_pow,cols,mul_sum]
    apply sum_le_sum
    intro l _
    rw [← mul_pow]
    exact pow_le_pow_left₀ (len_nn _) (a _) 2
  rw [mul_assoc]
  refine e.trans (mul_le_mul_of_nonneg_left ?_ p)
  apply (sq_le_sq₀ (len_nn _) (mul_nonneg q (len_nn _))).mp
  rw [rows,mul_pow,rows,mul_sum]
  apply sum_le_sum
  intro i _
  simp only [kron_apply,← mul_pow]
  exact pow_le_pow_left₀ (len_nn _) (b _) 2

lemma Lower.power {A : I → J → ℂ} {M : ℝ} (a : Lower A M) (p : 0 ≤ M) (n : ℕ) :
    Lower (tensor A n) (M^n) := by
  induction n with
  | zero =>
    change Lower (fun _ _ : Unit => (1:ℂ)) _
    intro x
    apply (sq_le_sq₀ (len_nn _) (by rw [pow_zero,one_mul];exact len_nn _)).mp
    simp [len_sq,applyM]
  | succ n ih =>
    rw [pow_succ']
    exact a.product ih p (pow_nonneg p _)

def joint [DecidableEq K] (A : I → J → ℂ) (n : ℕ) (x : K × Word J n → ℂ) :=
  applyM (kron (ident K) (tensor A n)) x

omit [Fintype I] in
lemma joint_row [DecidableEq K] (A : I → J → ℂ) (n : ℕ) (x : K × Word J n → ℂ)
    (k : K) (i : Word I n) :
    joint A n x (k,i) = applyM (tensor A n) (fun j => x (k,j)) i := by
  rw [joint,kron_apply',identity]

lemma joint_lower [DecidableEq K] {A : I → J → ℂ} {M : ℝ}
    (h : Lower A M) (p : 0 ≤ M) (n : ℕ) (x : K × Word J n → ℂ) :
    len x ≤ M^n*len (joint A n x) := by
  have id : Lower (ident K) 1 := fun x => by rw [identity,one_mul]
  simpa only [one_mul,joint] using id.product (h.power p n) zero_le_one (pow_nonneg p _) x

lemma joint_close [DecidableEq K] {A B : I → J → ℂ} {c : ℝ}
    (h : Rel (A-B) B c) (p : 0 ≤ c) {n : ℕ} (m : n*c ≤ 1/4)
    (x : K × Word J n → ℂ) : len (joint A n x - joint B n x) ≤ len (joint B n x)/2 := by
  have t := (telescoping h p n).right (sub_nonneg.mpr (one_le_pow₀ (by linarith))) (ident K) x
  rw [right_diff,map_sub] at t
  refine t.trans ?_
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right (by simpa using small_error p n m) (len_nn _)

abbrev State (I : Type) := EuclideanSpace ℂ I
def state (x : I → ℂ) : State I := WithLp.toLp 2 x

lemma test_error {u v : I → ℂ} (h : len (v-u) ≤ len u/2)
    (T : State I →ₗᵢ[ℂ] Double (State I)) :
    len u^2 ≤ 4*(‖(T (state u)).snd‖^2 + ‖(T (state v)).fst‖^2) := by
  have z := (Test.stop T).uniform (state u) (state v)
  rw [penalty,norm_sub_rev] at z
  change len u^2 ≤ 2*(len (v-u)^2+_+_) at z
  linarith [pow_le_pow_left₀ (len_nn _) h 2]

/-- The filter inequality is the cost of applying the two environment maps
to the physical error vectors. No restrictions are put on the input array. -/
theorem filtered_error [DecidableEq K] {A B : I → J → ℂ} {c M D E : ℝ}
    (approx : Rel (A-B) B c) (inj : Lower B M) (p : 0 ≤ c) (q : 0 < M) (d : 0 < D)
    {n : ℕ} (m : n*c ≤ 1/4) (x : K × Word J n → ℂ) (hx : len x = 1)
    (T : State (K × Word I n) →ₗᵢ[ℂ] Double (State (K × Word I n)))
    (filter : ‖(T (state (joint B n x))).snd‖^2+‖(T (state (joint A n x))).fst‖^2 ≤
      (D^n)^2*(2*E)) : 1/(8*((D*M)^n)^2) ≤ E := by
  have l := joint_lower inj q.le n x
  rw [hx] at l
  have a := pow_le_pow_left₀ zero_le_one l 2
  rw [one_pow,mul_pow] at a
  have b := test_error (joint_close approx p m x) T
  rw [div_le_iff₀ (by positivity),mul_pow D M]
  linarith only [a,mul_le_mul_of_nonneg_left b (sq_nonneg (M^n)),
    mul_le_mul_of_nonneg_left filter (sq_nonneg (M^n))]

theorem parallel_log {E C : ℝ} (c : 0 < C) {n : ℕ} (hn : 0 < n) (d : ℕ)
    (h : 1/(8*((C*(n:ℝ)^d)^n)^2) ≤ E) :
    -Real.log E ≤ 2*d*n*Real.log n + 2*n*Real.log C + Real.log 8 := by
  have p : (0:ℝ) < n := by exact_mod_cast hn
  have e := Real.log_le_log (by positivity) h
  rw [one_div,Real.log_inv,Real.log_mul (by norm_num) (by positivity),Real.log_pow,Real.log_pow,
    Real.log_mul c.ne' (by positivity),Real.log_pow] at e
  norm_num at e
  linarith

end Quantum.FilterPower
