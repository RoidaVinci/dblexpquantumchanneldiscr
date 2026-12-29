import Quantum.Spin.Tensor.Words

/-! # Probe amplitudes that realize a schedule -/

/-! ## Word Plan -/

noncomputable section
open Real Finset
namespace Quantum.Spin.Batch.Tensor
variable {b : ℕ}

def factor (n : ℕ) : Letter → ℝ
  | .c => 2
  | .b => 1+2*n
  | .a => 0

def load (w : Word b) (n : ℕ) := ∏ i, factor n (w i)
def hits (j : Result b) := #{i | j i = false}
def allA (b : ℕ) : Result b := fun _ => true
def dark (b : ℕ) : Word b := fun _ => .a

lemma alphabet (f : Letter → ℝ) : (∑ i, f i) = f .c + f .b + f .a := by
  change (∑ i ∈ ({Letter.c,Letter.b,Letter.a} : Finset Letter), f i) = _
  simp;ring

lemma load_range (w : Word b) (n : ℕ) : load w n ∈ Set.Icc (0:ℝ) (t n ^ b) := by
  have h (i : Fin b) : factor n (w i) ∈ Set.Icc (0:ℝ) (t n) := by
    cases w i <;> simp [t,factor] <;> linarith [Nat.cast_nonneg (α:=ℝ) n]
  refine ⟨prod_nonneg fun i _ => (h i).1,?_⟩
  exact (prod_le_prod (fun i _ => (h i).1) (fun i _ => (h i).2)).trans_eq (by simp)

lemma load_sum (n b : ℕ) : (∑ w : Word b, load w n) = (3+2*(n:ℝ))^b := by
  unfold load
  rw [← Fintype.prod_sum (fun (_ : Fin b) (l : Letter) => factor n l)]
  simp [alphabet,factor,show 2+(1+2*(n:ℝ))=3+2*n by ring]

lemma total_load (D : Law) (b : ℕ) : (∑ w : Word b, D.E (load w)) = D.M b := by
  have a := exchange D (fun w : Word b => load w) (fun _ => 1) b load_range
  simpa only [mul_one,load_sum,Law.M] using a.symm

def kernel (j : Result b) (s : Bool) (w : Word b) :=
  if s then mass w j * phase w j else mass w j

theorem product_identity (j : Result b) (s : Bool) (n : ℕ) :
    (∑ w, load w n * kernel j s w) = ((if s then 0 else 2)+2*(n:ℝ))^hits j := by
  let g := fun (i : Fin b) (l : Letter) => factor n l * (weight l (j i) * (if s then sign l (j i) else 1))
  have h (w : Word b) : load w n * kernel j s w = ∏ i, g i (w i) := by
    cases s <;> simp only [load,kernel,mass,phase,g,if_true,Bool.false_eq_true,if_false,mul_one,
      prod_mul_distrib]
  have e (i : Fin b) : (∑ l, g i l) = if j i = false then (if s then 0 else 2)+2*(n:ℝ) else 1 := by
    rw [alphabet];unfold g;cases s <;> cases j i <;> norm_num [factor,weight,sign]; ring
  simp_rw [h]
  rw [← Fintype.prod_sum g]
  simp_rw [e]
  simp [prod_ite,hits]

theorem outcome_load (D : Law) (j : Result b) (s : Bool) :
    (∑ w, D.E (load w) * kernel j s w) = moment D (if s then 0 else 2) (hits j) := by
  rw [← exchange D load (kernel j s) b load_range]
  simp_rw [product_identity]; rfl

lemma hits_zero (j : Result b) : hits j = 0 ↔ j = allA b := by
  simp only [hits,card_eq_zero,filter_eq_empty_iff,mem_univ,true_implies]
  constructor
  · intro h;funext i;exact Bool.eq_true_of_not_eq_false (@h i)
  · rintro rfl;simp [allA]

lemma dark_kernel (j : Result b) (s : Bool) : kernel j s (dark b) = if j = allA b then 1 else 0 := by
  have a : phase (dark b) j = 1 := prod_eq_one (fun i _ => by cases h : j i <;> simp [dark,sign])
  have m : mass (dark b) j = if j = allA b then 1 else 0 := by
    split
    · rename_i h;subst j;simp [mass,dark,allA,weight]
    · rename_i h
      obtain ⟨i,hi⟩ := Function.ne_iff.mp h
      exact prod_eq_zero (mem_univ i) (by simp [dark,weight,show j i ≠ true from hi])
  simp [kernel,a,m]

def X (D : Law) (z : ℝ) (w : Word b) : ℂ := ↑(√(z*D.E (load w)))
def Y (m : ℝ) (w : Word b) : ℂ := if w = dark b then ↑(√m) else 0

lemma x_sq (D : Law) {z : ℝ} (hz : 0 ≤ z) (w : Word b) : ‖X D z w‖^2 = z*D.E (load w) := by
  have q : 0 ≤ D.E (load w) := by
    rw [← D.const 0]
    exact D.mono b (fun _ => le_rfl) (fun n => (load_range w n).1) (fun n => (load_range w n).2)
  simp [X,sq_abs,Real.sq_sqrt (mul_nonneg hz q)]

lemma y_sq {m : ℝ} (hm : 0 ≤ m) (w : Word b) : ‖Y m w‖^2 = if w = dark b then m else 0 := by
  by_cases h : w = dark b <;> simp [Y,h,sq_abs,Real.sq_sqrt hm]

theorem normalized_input (D : Law) {z m : ℝ} (hz : 0 ≤ z) (hm : 0 ≤ m) (b : ℕ) :
    (∑ w : Word b, ‖X D z w‖^2) = z*D.M b ∧ (∑ w : Word b, ‖Y m w‖^2) = m := by
  simp [x_sq D hz,y_sq hm,← mul_sum,total_load]

lemma x_output (D : Law) {z : ℝ} (hz : 0 ≤ z) (j : Result b) (s : Bool) :
    (∑ w, kernel j s w * ‖X D z w‖^2) = z*moment D (if s then 0 else 2) (hits j) := by
  rw [← outcome_load,mul_sum]
  apply sum_congr rfl;intro w _;rw [x_sq D hz];ring

lemma y_output {m : ℝ} (hm : 0 ≤ m) (j : Result b) (s : Bool) :
    (∑ w, kernel j s w * ‖Y m w‖^2) = if j = allA b then m else 0 := by
  simp [y_sq hm,mul_ite,dark_kernel]

theorem output (D : Law) {z m : ℝ} (hz : 0 ≤ z) (hm : 0 ≤ m) (j : Result b) :
    P (X D z) (Y m) j + M (X D z) (Y m) j = z*moment D 2 (hits j)+(if j = allA b then m else 0) ∧
    P (X D z) (Y m) j - M (X D z) (Y m) j = z*moment D 0 (hits j)-(if j = allA b then m else 0) := by
  constructor
  · rw [P,M,← sum_add_distrib]
    simp only [(split _ _ _ _).1,mul_add,sum_add_distrib]
    exact congrArg₂ (· + ·) (x_output D hz j false) (y_output hm j false)
  · rw [P,M,← sum_sub_distrib]
    simp only [(split _ _ _ _).2,mul_sub,sum_sub_distrib]
    exact congrArg₂ (· - ·) (x_output D hz j true) (y_output hm j true)

end Quantum.Spin.Batch.Tensor

end

/-! ## Tensor Schedule -/

noncomputable section
open Real Finset
namespace Quantum.Spin.Batch.Tensor
variable {b : ℕ}

theorem balance (D : Price) {z m : ℝ} (hz : 0 ≤ z) (hm : 0 ≤ m) (j : Result b) :
    P (X D.dist z) (Y m) j = D.w*M (X D.dist z) (Y m) j + (if j = allA b then z-D.w*m else 0) := by
  obtain ⟨a,c⟩ := output D.dist hz hm j
  by_cases h : j=allA b
  · simp only [(hits_zero j).mpr h,moment,pow_zero,Law.const,if_pos h] at a c ⊢
    linarith only [a,c,congrArg (fun u => D.w*u) a,congrArg (fun u => D.w*u) c]
  · have hj := mt (hits_zero j).mp h
    have e : moment D.dist 0 (hits j) = D.dist.r*moment D.dist 2 (hits j) := by
      have u := D.dist.shift (f:=fun n => ((0:ℝ)+2*n)^hits j) (hits j) (moment_range (by norm_num) _)
      have r : (fun n : ℕ => ((0:ℝ)+2*((n+1:ℕ):ℝ))^hits j) = (fun n : ℕ => (2+2*(n:ℝ))^hits j) := by
        funext n;push_cast;ring
      rw [r] at u
      simpa only [moment,Nat.cast_zero,mul_zero,zero_add,zero_pow hj] using u
    rw [if_neg h,add_zero] at a
    rw [if_neg h,sub_zero,e] at c
    rw [if_neg h,add_zero,← D.weight,Law.W,div_mul_eq_mul_div,eq_div_iff (sub_pos.mpr D.dist.hi).ne']
    linarith only [c,congrArg (fun u => D.dist.r*u) a]

def DisjointPair {G : Type} [NormedAddCommGroup G] (x y : Word b → G) := ∀ w, x w = 0 ∨ y w = 0

lemma disjoint_plan (D : Law) (z m : ℝ) (hb : 1 ≤ b) :
    DisjointPair (b:=b) (X D z) (Y m) := by
  intro w
  by_cases h : w = dark b
  · subst w
    have k : load (dark b) = fun _ => 0 := by
      funext n
      exact prod_eq_zero (mem_univ (⟨0,hb⟩ : Fin b)) (by simp [dark,factor])
    left;simp [X,k,Law.const]
  · right;simp [Y,h]

/-- Each batch uses actual word amplitudes with disjoint halves. Each
conditional pair is specified by its two orthogonal squared norms. -/
inductive Plan : List ℕ → ℝ → ℝ → ℝ → Prop
  | terminal {p m : ℝ} (hm : 0 ≤ m) (h : m ≤ p) : Plan [] p m (p-m)
  | call {b : ℕ} {s : List ℕ} (x y : Word b → ℂ) (h : DisjointPair x y)
      {e : Result b → ℝ} (child : ∀ j, Plan s (P x y j) (M x y j) (e j)) :
      Plan (b::s) (∑ w, ‖x w‖^2) (∑ w, ‖y w‖^2) (∑ j, e j)

theorem Plan.test {s : List ℕ} {p m e : ℝ} (q : Plan s p m e) : Test base (· = s) p m e := by
  induction q with
  | terminal hm h => exact .stop rfl hm (sub_nonneg.mpr h) (by simp [base])
  | @call b s x y h e _ ih =>
    have a : (fun t => b::t = b::s) = (fun t => t = s) := by funext t;simp
    exact .call (block x y) (e:=e) (by rw [a];exact ih)

theorem build (s : List ℕ) (good : ∀ i ∈ s, 1 ≤ i) {p m : ℝ} (hm : 0 ≤ m)
    (h : (schedule s).w*m ≤ p) : Plan s p m (p/(schedule s).w-m) := by
  induction s generalizing p m with
  | nil =>
    simp only [schedule,base,one_mul,div_one] at h ⊢
    exact .terminal hm h
  | cons b s ih =>
    let D := schedule s
    have pw : 0 < D.w := lt_of_lt_of_le zero_lt_one D.ge
    have dm : 0 < D.dist.M b := lt_of_lt_of_le zero_lt_one (mpos D b)
    let z := p/D.dist.M b
    have l : D.w*m ≤ z := (le_div_iff₀ dm).mpr (by
      change D.w * D.dist.M b * m ≤ p at h
      linarith only [h])
    have hz := (mul_nonneg pw.le hm).trans l
    let e := fun j : Result b => if j = allA b then z/D.w-m else 0
    have child (j : Result b) : Plan s (P (X D.dist z) (Y m) j) (M (X D.dist z) (Y m) j) (e j) := by
      have r := balance D hz hm j
      have v : 0 ≤ M (X D.dist z) (Y m) j := sum_nonneg fun w _ => sq_nonneg _
      have y : D.w * M (X D.dist z) (Y m) j ≤ P (X D.dist z) (Y m) j := by
        rw [r];apply le_add_of_nonneg_right;split <;> linarith
      have g := ih (fun i hi => good i (List.mem_cons_of_mem _ hi)) v y
      have a : e j = P (X D.dist z) (Y m) j/D.w - M (X D.dist z) (Y m) j := by
        rw [r];unfold e;split <;> field_simp <;> ring
      rw [a];exact g
    have u := Plan.call _ _ (disjoint_plan D.dist z m (good b (by simp))) child
    rw [(normalized_input D.dist hz hm b).1,(normalized_input D.dist hz hm b).2,
      show z*D.dist.M b=p from div_mul_cancel₀ _ dm.ne',show ∑ j, e j = z/D.w-m by simp [e]] at u
    have a : p/(schedule (b::s)).w = z/D.w := by
      change p/(D.w*D.dist.M b) = (p/D.dist.M b)/D.w
      simp only [div_eq_mul_inv,mul_inv_rev];ring
    rw [a];exact u

theorem optimum (s : List ℕ) (good : ∀ i ∈ s, 1 ≤ i) :
    IsLeast {e | Plan s 1 0 e} (1/(schedule s).w) := by
  refine ⟨by simpa using build (p:=1) (m:=0) s good le_rfl (by simp),?_⟩
  exact fun _ a => fixed_schedule (Plan.test a)

end Quantum.Spin.Batch.Tensor

end
