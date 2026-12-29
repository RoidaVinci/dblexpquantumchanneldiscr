import Quantum.Spin.Detector.SpinGates
import Quantum.Memory.Capacity.CapacityRate

/-! # Classical storage and parallel probes -/

/-! ## Classical -/

noncomputable section
open Real Set Finset Quantum.Individual
open scoped InnerProductSpace
namespace Quantum.Spin.Record

variable {I H G : Type} [Fintype I] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]

def root (u v : ℝ) := √(u*v)

lemma combine {p q : I → ℝ} (a : ∀ i, 0 ≤ p i) (b : ∀ i, 0 ≤ q i) :
    ∑ i, root (p i) (q i) ≤ root (∑ i, p i) (∑ i, q i) := by
  have h := sum_mul_sq_le_sq_mul_sq (univ : Finset I) (fun i => √(p i)) (fun i => √(q i))
  simp only [Real.sq_sqrt (a _),Real.sq_sqrt (b _)] at h
  apply Real.le_sqrt_of_sq_le
  simpa only [root,Real.sqrt_mul (a _)] using h

lemma lower_product {x y : H} {u : ℝ} (hu : 0 ≤ u) :
    u + |‖x‖^2-‖y‖^2| ≤ root (u+‖x+y‖^2) (u+‖x-y‖^2) := by
  have l : |‖x‖^2-‖y‖^2| ≤ ‖x+y‖*‖x-y‖ := by
    have k := (Complex.abs_re_le_norm ⟪x+y,x-y⟫_ℂ).trans (norm_inner_le_norm _ _)
    have self (v : H) : (⟪v,v⟫_ℂ).re = ‖v‖^2 := inner_self_eq_norm_sq (𝕜:=ℂ) v
    rw [inner_add_left,inner_sub_right,inner_sub_right,Complex.add_re,Complex.sub_re,Complex.sub_re,
      self,self,← inner_conj_symm x y,Complex.conj_re] at k
    exact le_trans (le_of_eq (congrArg abs (by ring))) k
  apply (add_le_add_right l u).trans
  apply Real.le_sqrt_of_sq_le
  nlinarith only [mul_nonneg hu (sq_nonneg (‖x+y‖-‖x-y‖))]

lemma lower_min {x y : H} (u : ℝ) : u + ‖x‖^2 + ‖y‖^2 - 2*root (‖x‖^2) (‖y‖^2) ≤
    min (u+‖x+y‖^2) (u+‖x-y‖^2) := by
  have h := abs_le.mp ((Complex.abs_re_le_norm ⟪x,y⟫_ℂ).trans (norm_inner_le_norm _ _))
  change -(‖x‖ * ‖y‖) ≤ RCLike.re ⟪x,y⟫_ℂ ∧ RCLike.re ⟪x,y⟫_ℂ ≤ ‖x‖ * ‖y‖ at h
  rw [@norm_add_sq ℂ,@norm_sub_sq ℂ,root,Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (norm_nonneg _)]
  exact le_min (by linarith [h.1]) (by linarith [h.2])

structure Law (I : Type) [Fintype I] (u v : I → ℝ) : Prop where
  hu : ∀ i, 0 ≤ u i
  hv : ∀ i, 0 ≤ v i
  su : ∑ i, u i = 1
  sv : ∑ i, v i = 1
  affinity : 1/3 ≤ ∑ i, root (u i) (v i)
  minority : 1-√(1/2) ≤ ∑ i, min (u i) (v i)

/-- The common letter may contribute any identical classical distribution.
The other letter is measured through arbitrary Kraus maps on its tag and reference. -/
theorem measurement (M : Channel I H G) (x y : H) (u : I → ℝ) (hu : ∀ i, 0 ≤ u i)
    (eq : ‖x‖^2+‖y‖^2+(∑ i, u i)=1) (common : ‖y‖^2 ≤ ∑ i, u i)
    (orth : RCLike.re ⟪x,y⟫_ℂ = 0) :
    Law I (fun i => u i+‖M.A i (x+y)‖^2) (fun i => u i+‖M.A i (x-y)‖^2) := by
  refine ⟨fun i => add_nonneg (hu i) (sq_nonneg _),fun i => add_nonneg (hu i) (sq_nonneg _),
    ?_,?_,?_,?_⟩
  · rw [sum_add_distrib,M.total,@norm_add_sq ℂ,orth];linarith
  · rw [sum_add_distrib,M.total,@norm_sub_sq ℂ,orth];linarith
  · simp only [map_add,map_sub]
    refine le_trans ?_ (sum_le_sum (fun i _ => lower_product (x:=M.A i x) (y:=M.A i y) (hu i)))
    rw [sum_add_distrib]
    have z := Finset.abs_sum_le_sum_abs (fun i => ‖M.A i x‖^2-‖M.A i y‖^2) univ
    rw [sum_sub_distrib,M.total,M.total] at z
    linarith only [eq,common,z,le_abs_self (‖x‖^2-‖y‖^2),abs_nonneg (‖x‖^2-‖y‖^2)]
  · simp only [map_add,map_sub]
    refine le_trans ?_ (sum_le_sum (fun i _ => lower_min (x:=M.A i x) (y:=M.A i y) (u i)))
    rw [sum_sub_distrib,sum_add_distrib,sum_add_distrib,M.total,M.total,← mul_sum]
    have h := combine (p:=fun i => ‖M.A i x‖^2) (q:=fun i => ‖M.A i y‖^2)
      (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
    rw [M.total,M.total] at h
    have a : 2*root (‖x‖^2) (‖y‖^2) ≤ √(1/2) := by
      apply Real.le_sqrt_of_sq_le
      rw [mul_pow,root,Real.sq_sqrt (by positivity)]
      nlinarith only [sq_nonneg (‖x‖^2-2*‖y‖^2),pow_le_pow_left₀ (by positivity)
        (show ‖x‖^2 + 2*‖y‖^2 ≤ 1 by linarith) 2]
    linarith only [a,eq,h]

inductive Tree (leaf : ℝ → ℝ → ℝ) : ℕ → ℝ → ℝ → ℝ → Prop
  | done {p q e : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (he : leaf p q ≤ e) : Tree leaf 0 p q e
  | ask {J : Type} [Fintype J] {n : ℕ} {p q : ℝ} {u v e : J → ℝ}
      (hp : 0 ≤ p) (hq : 0 ≤ q) (h : Law J u v)
      (next : ∀ i, Tree leaf n (p*u i) (q*v i) (e i)) : Tree leaf (n+1) p q (∑ i, e i)

variable {p q e : ℝ} {n : ℕ}

lemma split {u v : I → ℝ} (h : Law I u v) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    root p q ≤ 3 * ∑ i, root (p*u i) (q*v i) := by
  have k (i : I) : root (p*u i) (q*v i) = root p q * root (u i) (v i) := by
    unfold root;rw [show p*u i*(q*v i) = p*q*(u i*v i) by ring,Real.sqrt_mul (mul_nonneg hp hq)]
  simp_rw [k,← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left h.affinity (show 0 ≤ root p q by unfold root;positivity)]

theorem abstain (h : Tree root n p q e) : root p q ≤ 3^n*e := by
  induction h with
  | done hp hq he => simpa using he
  | ask hp hq law _ ih =>
    apply (split law hp hq).trans
    rw [pow_succ',mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 3)
    rw [mul_sum];exact sum_le_sum fun i _ => ih i

theorem estimate (h : Tree min n p q e) : 0 ≤ e ∧ root p q ≤ 3^n*root (p+q) e := by
  induction h with
  | @done p q e hp hq he =>
    refine ⟨(le_min hp hq).trans he,?_⟩
    rw [pow_zero,one_mul]
    apply Real.sqrt_le_sqrt
    rcases le_total p q with h|h
    · rw [min_eq_left h] at he
      nlinarith [mul_le_mul_of_nonneg_left he (add_nonneg hp hq)]
    · rw [min_eq_right h] at he
      nlinarith [mul_le_mul_of_nonneg_left he (add_nonneg hp hq)]
  | @ask J _ n p q u v e hp hq law _ ih =>
    refine ⟨sum_nonneg fun i _ => (ih i).1,(split law hp hq).trans ?_⟩
    have c := combine (p:=fun i => p*u i+q*v i) (q:=e)
      (fun i => add_nonneg (mul_nonneg hp (law.hu i)) (mul_nonneg hq (law.hv i))) (fun i => (ih i).1)
    rw [sum_add_distrib,← mul_sum,← mul_sum,law.su,law.sv,mul_one,mul_one] at c
    rw [pow_succ',mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply le_trans _ (mul_le_mul_of_nonneg_left c (by positivity : (0:ℝ) ≤ 3^n))
    rw [mul_sum];exact sum_le_sum fun i _ => (ih i).2

theorem classical_floor (h : Tree min n 1 1 e) : (1:ℝ)/9^n/4 ≤ e/2 := by
  have a := (estimate h).2
  simp only [root,one_mul,Real.sqrt_one] at a
  have k := pow_le_pow_left₀ (by norm_num) a 2
  rw [mul_pow,Real.sq_sqrt (mul_nonneg (by norm_num) (estimate h).1),← pow_mul,mul_comm n, pow_mul,
    show (3:ℝ)^2=9 by norm_num] at k
  field_simp
  linarith

lemma minority (h : Tree min n p q e) : (1-√(1/2))^n * min p q ≤ e := by
  have z : 0 ≤ 1-√(1/2) := sub_nonneg.mpr (Real.sqrt_le_one.mpr (by norm_num))
  induction h with
  | done hp hq he => simpa using he
  | @ask J _ n p q u v e hp hq law _ ih =>
    have step (i : J) : min p q * min (u i) (v i) ≤ min (p*u i) (q*v i) := by
      have a := le_min (law.hu i) (law.hv i)
      exact le_min (mul_le_mul (min_le_left _ _) (min_le_left _ _) a hp)
        (mul_le_mul (min_le_right _ _) (min_le_right _ _) a hq)
    rw [pow_succ,mul_assoc,mul_comm (1-√(1/2))]
    apply le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left law.minority (le_min hp hq)) (pow_nonneg z n))
    rw [mul_sum,mul_sum]
    exact sum_le_sum fun i _ => (mul_le_mul_of_nonneg_left (step i) (pow_nonneg z n)).trans (ih i)

theorem two_classical (h : Tree min 2 1 1 e) : 0.04289 ≤ e/2 := by
  have k := minority h
  rw [min_self,mul_one] at k
  have b : √(1/2) ≤ 0.70711 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  nlinarith only [k,b,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2)]

theorem dephasing_branch {r E : ℝ} (hr : 0 ≤ r) (h : Tree min n 1 1 e)
    (branch : (2*r)^(n-1)*(e/2) ≤ E) : (2*r)^(n-1)*((1:ℝ)/9^n/4) ≤ E :=
  (mul_le_mul_of_nonneg_left (classical_floor h) (by positivity)).trans branch

open Quantum.Individual.Examples Quantum.QutritDevice in
theorem symmetric_pair : Capacity.quantumCapacity (kernel (symmetricMemory 1)) = 0 ∧
    ∃ (f : ℕ → ℝ) (L : ℝ), (∀ n, f n ∈ FixedSymmetric.risks plus minus 1 n) ∧
      0 < L ∧ Rate f 2 L ∧ Rate (Physical.optimum plus minus 2) 2 L :=
  ⟨Capacity.Shareable.zero_capacity (symmetric_shareable 1) (by decide),
    fixed_fast (m:=1) (by decide)⟩

end Quantum.Spin.Record

end

/-! ## Parallel Two -/

noncomputable section
open Real Set Finset Quantum.Height
namespace Quantum.Spin.ParallelTwo

abbrev Word := Fin 3 × Fin 3
abbrev Out := Bool × Bool
def entry (r : ℝ) (l : Bool) (i : Fin 3) := if l then ![r,0,1] i else ![r-1,1,0] i
def K (r : ℝ) (o : Out) (w : Word) := entry r o.1 w.1 * entry r o.2 w.2
def extra (s : ℝ) := s^2/(2*(1-s))
def line (r s : ℝ) (o : Out) :=
  let d := 2*(1-r)/r
  let v := (1+d)*s+d*extra s
  if o.1 then (if o.2 then (1+d)^2*s+d^2*extra s+2*d*extra v else v)
  else (if o.2 then v else s)

def price (s k : ℝ) := s * max k 0 - s/(1-s)*max (-k) 0
def Certificate (r s : ℝ) : Prop := (∀ o, line r s o ∈ Ico (0:ℝ) 1) ∧
  ∀ w, s ≤ ∑ o, price (line r s o) (K r o w)

set_option maxHeartbeats 2500000 in
theorem balanced_cert : Certificate (1/2) 0.08712 := by
  constructor
  · rintro ⟨i,j⟩;cases i <;> cases j <;> norm_num [line,extra]
  · rintro ⟨i,j⟩;fin_cases i <;> fin_cases j <;>
      norm_num [Fintype.sum_prod_type,Fintype.sum_bool,K,entry,line,extra,price,max_def]

set_option maxHeartbeats 2500000 in
theorem tilted_cert : Certificate 0.48 0.0789 := by
  constructor
  · rintro ⟨i,j⟩;cases i <;> cases j <;> norm_num [line,extra]
  · rintro ⟨i,j⟩;fin_cases i <;> fin_cases j <;>
      norm_num [Fintype.sum_prod_type,Fintype.sum_bool,K,entry,line,extra,price,max_def]

variable {G H : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The surviving tensor words have orthogonal tags at a fixed output.
Unused coordinates are zero, so a measurement on the whole space is allowed. -/
def piece (k : Word → ℝ) (x : Ref Word G) := vec fun w => amp (max (k w) 0) (x w)

lemma piece_mass (k : Word → ℝ) (x : Ref Word G) :
    ‖piece k x‖^2 = ∑ w, max (k w) 0 * ‖x w‖^2 := by
  rw [piece,vec_mass];unfold mass
  exact sum_congr rfl fun i _ => amp_sq (le_max_right _ _) _

def error (r : ℝ) (x : Ref Word G) (M : Out → Ref Word G →ₗᵢ[ℂ] Double H) :=
  (∑ o, readError (M o) (piece (K r o) x) (piece (fun w => -K r o w) x)) / 2

theorem bound {r s : ℝ} (h : Certificate r s) (x : Ref Word G) (hx : ‖x‖=1)
    (M : Out → Ref Word G →ₗᵢ[ℂ] Double H) : s/2 ≤ error r x M := by
  have step (o : Out) : (∑ w, price (line r s o) (K r o w)*‖x w‖^2) ≤
      readError (M o) (piece (K r o) x) (piece (fun w => -K r o w) x) := by
    apply le_trans _ (read_lower _ _ _)
    refine le_trans ?_ (tangent (sq_nonneg _) (sq_nonneg _) (h.1 o))
    rw [piece_mass,piece_mass,mul_sum,mul_sum,← sum_sub_distrib]
    exact le_of_eq (sum_congr rfl (fun i _ => by unfold price;ring))
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply le_trans _ (sum_le_sum fun i _ => step i)
  rw [sum_comm]
  calc
    s = ∑ w, s*‖x w‖^2 := by rw [← mul_sum,← PiLp.norm_sq_eq_of_L2,hx,one_pow,mul_one]
    _ ≤ _ := sum_le_sum (fun w _ => by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (h.2 _) (sq_nonneg _))

theorem floors (x : Ref Word G) (hx : ‖x‖=1) (M : Out → Ref Word G →ₗᵢ[ℂ] Double H) :
    0.04356 ≤ error (1/2) x M ∧ 0.03945 ≤ error 0.48 x M := by
  constructor
  · exact le_trans (by norm_num) (bound balanced_cert x hx M)
  · exact le_trans (by norm_num) (bound tilted_cert x hx M)

end Quantum.Spin.ParallelTwo

end
