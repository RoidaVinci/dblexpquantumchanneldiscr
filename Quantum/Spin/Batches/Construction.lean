import Quantum.Spin.Batches.Recurrence

/-! # Weights that attain the bound and four-call examples -/

/-! ## Batch Weights -/

noncomputable section
open Real Set Finset
namespace Quantum.Spin.Batch

def moment (D : Law) (a : ℝ) (i : ℕ) := D.E (fun n => (a+2*n)^i)
def coeff (D : Law) (b : ℕ) (a : ℝ) (i : Fin (b+1)) := (b.choose i.val:ℝ)*moment D a i.val

lemma moment_range {a : ℝ} (ha : a ∈ Icc (0:ℝ) 3) (i n : ℕ) :
    (a+2*(n:ℝ))^i ∈ Icc 0 (t n ^ i) := by
  obtain ⟨hu,hv⟩ := ha
  exact ⟨by positivity,pow_le_pow_left₀ (by positivity) (by unfold t;linarith) _⟩

lemma coeff_pos (D : Law) (b : ℕ) {a : ℝ} (ha : a ∈ Icc (0:ℝ) 3) (i : Fin (b+1)) :
    0 ≤ coeff D b a i := by
  apply mul_nonneg (by positivity)
  rw [← D.const 0]
  exact D.mono i.val (fun _ => le_rfl) (fun n => (moment_range ha i.val n).1)
    (fun n => (moment_range ha i.val n).2)

lemma coeff_zero (D : Law) (b : ℕ) (a : ℝ) : coeff D b a 0 = 1 := by
  simp [coeff,moment,D.const]

lemma coeff_shift (D : Law) (b : ℕ) {i : Fin (b+1)} (h : i ≠ 0) :
    coeff D b 0 i = D.r * coeff D b 2 i := by
  have hn : i.val ≠ 0 := fun z => h (Fin.ext z)
  have u := D.shift (f:=fun n => ((0:ℝ)+2*n)^i.val) i.val (moment_range (by norm_num) _)
  have r : (fun n : ℕ => ((0:ℝ)+2*((n+1:ℕ):ℝ))^i.val) = (fun n : ℕ => (2+2*(n:ℝ))^i.val) := by
    funext n;push_cast;ring
  rw [r] at u
  simp only [Nat.cast_zero,mul_zero,add_zero,zero_pow hn,zero_add] at u
  unfold coeff moment
  simp only [zero_add,u];ring

theorem binomial (D : Law) (b : ℕ) {a : ℝ} (ha : a ∈ Icc (0:ℝ) 3) (z : ℝ) :
    (∑ i : Fin (b+1), z^(b-i.val) * coeff D b a i) = D.E (fun n => (z+a+2*n)^b) := by
  let f := fun (i : Fin (b+1)) (n : ℕ) => (a+2*(n:ℝ))^i.val
  have h (i : Fin (b+1)) (n : ℕ) : f i n ∈ Icc 0 (t n ^ b) := by
    have z := moment_range ha i.val n
    exact ⟨z.1,z.2.trans (pow_le_pow_right₀ (by unfold t;linarith [Nat.cast_nonneg (α:=ℝ) n])
      (Nat.le_of_lt_succ i.isLt))⟩
  refine Eq.trans ?_ ((exchange D f (fun i => z^(b-i.val)*(b.choose i.val:ℝ)) b h).symm.trans ?_)
  · apply sum_congr rfl
    intro i _
    unfold coeff moment f;ring
  · congr 1
    funext n
    rw [show z+a+2*(n:ℝ) = (a+2*n)+z by ring,add_pow,← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro i _
    unfold f;ring

lemma shifted (D : Law) {b : ℕ} (n : ℕ) (s : ℝ) (h : s ∈ Icc (0:ℝ) 3) :
    (∑ i : Fin (b+1), t n ^ (b-i.val) * coeff D b s i) =
      (∑ i : Fin (b+1), ((t n+s-1)/2)^(b-i.val) * (2^(b-i.val)*coeff D b 1 i)) := by
  rw [binomial D b h]
  have z : (fun j : ℕ => (t n+s+2*(j:ℝ))^b) = (fun j : ℕ => (t n+s-1+1+2*(j:ℝ))^b) := by
    funext j;ring
  rw [z,← binomial D b (a:=1) (by norm_num)]
  apply sum_congr rfl
  intro i _
  rw [← mul_assoc,← mul_pow,div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]

def incoming (D : Law) (b : ℕ) (i : Fin (b+1)) := 2^(b-i.val) * coeff D b 1 i

theorem normalized (D : Law) (b : ℕ) : ∑ i, incoming D b i = D.M b := by
  have z := binomial D b (a:=1) (by norm_num) 2
  norm_num [incoming,Law.M] at z ⊢
  exact z

def pp (D : Law) (b : ℕ) (i : Fin (b+1)) := (coeff D b 2 i + coeff D b 0 i)/2
def mm (D : Law) (b : ℕ) (i : Fin (b+1)) := (coeff D b 2 i - coeff D b 0 i)/2

lemma child_balance (D : Law) (b : ℕ) {i : Fin (b+1)} (h : i ≠ 0) :
    pp D b i = D.W * mm D b i ∧ 0 ≤ mm D b i := by
  have p := coeff_pos D b (a:=2) (by norm_num) i
  unfold pp mm
  rw [coeff_shift D b h,Law.W]
  have a := sub_pos.mpr D.hi
  constructor
  · field_simp
  · nlinarith [mul_nonneg p a.le]

end Quantum.Spin.Batch

end

/-! ## Batch Build -/

noncomputable section
open Real Set Finset
namespace Quantum.Spin.Batch

abbrev Idx (b : ℕ) := Fin (b+1)
def ccol (b : ℕ) : Option (Idx b) → ℕ
  | none => 0
  | some i => b-i.val
def acol (b : ℕ) : Option (Idx b) → ℕ
  | none => b
  | some _ => 0
def letters (b : ℕ) (i : Idx b) := b - i.val
def frontIn (D : Law) (b : ℕ) (z : ℝ) : Option (Idx b) → ℝ
  | none => 0
  | some i => z * incoming D b i
def backIn (b : ℕ) (m : ℝ) : Option (Idx b) → ℝ
  | none => m
  | some _ => 0
def frontOut (D : Law) (b : ℕ) (z : ℝ) (i : Idx b) := z * pp D b i
def backOut (D : Law) (b : ℕ) (z m : ℝ) (i : Idx b) := z * mm D b i + if i = 0 then m else 0

lemma sums (D : Law) (b : ℕ) (z m : ℝ) :
    ∑ i, frontIn D b z i = z*D.M b ∧ ∑ i, backIn b m i = m := by
  simp [Fintype.sum_option,frontIn,backIn,← mul_sum,normalized]

lemma signed_eq (D : Law) (b : ℕ) (z m : ℝ) (n : ℕ) :
    (∑ j, t n ^ letters b j * (frontOut D b z j-backOut D b z m j)) =
      ∑ i, val (ccol b i) (acol b i) n * (frontIn D b z i-backIn b m i) := by
  have a (j : Idx b) : frontOut D b z j-backOut D b z m j =
      z*coeff D b 0 j - (if j = 0 then m else 0) := by unfold frontOut backOut pp mm;ring
  simp only [a,mul_sub,Finset.sum_sub_distrib,mul_ite,mul_zero,sum_ite_eq',
    Fintype.sum_option,ccol,acol,frontIn,backIn,val,letters,Fin.val_zero,tsub_zero,pow_zero,mul_one,
    one_mul]
  have h := shifted D (b:=b) n 0 (by norm_num)
  rw [show (t n+0-1)/2 = 1+(n:ℝ) by unfold t;ring] at h
  simp_rw [mul_left_comm _ z _,← mul_sum]
  unfold incoming
  rw [h];simp

lemma mass_eq (D : Law) (b : ℕ) (z m : ℝ) (n : ℕ) :
    (∑ j, t n ^ letters b j * (frontOut D b z j+backOut D b z m j)) =
      ∑ i, total (ccol b i) (acol b i) n * (frontIn D b z i+backIn b m i) := by
  have a (j : Idx b) : frontOut D b z j+backOut D b z m j =
      z*coeff D b 2 j + (if j = 0 then m else 0) := by unfold frontOut backOut pp mm;ring
  simp only [a,mul_add,Finset.sum_add_distrib,mul_ite,mul_zero,sum_ite_eq',
    Fintype.sum_option,ccol,acol,frontIn,backIn,total,letters,Fin.val_zero,tsub_zero,pow_zero,mul_one,
    one_mul,zero_add]
  have h := shifted D (b:=b) n 2 (by norm_num)
  rw [show (t n+2-1)/2 = 2+(n:ℝ) by unfold t;ring] at h
  simp_rw [mul_left_comm _ z _,← mul_sum]
  unfold incoming
  rw [h];simp

theorem construction (D : Law) (b : ℕ) {z m : ℝ} (hz : 0 ≤ z) (hm : 0 ≤ m) :
    Block b (ccol b) (acol b) (letters b) (frontIn D b z) (backIn b m)
      (frontOut D b z) (backOut D b z m) := by
  refine ⟨?_,fun i => Nat.sub_le _ _,?_,?_,signed_eq _ _ _ _,mass_eq _ _ _ _⟩
  · intro i;cases i <;> simp [ccol,acol]
  · intro i;cases i with
    | none => exact le_rfl
    | some i => exact mul_nonneg hz (mul_nonneg (by positivity) (coeff_pos D b (by norm_num) i))
  · intro i;cases i <;> simp [backIn,hm]

lemma balance (P : Price) (b : ℕ) {z m : ℝ} (hz : 0 ≤ z) (hm : 0 ≤ m)
    (i : Idx b) : 0 ≤ backOut P.dist b z m i ∧
    frontOut P.dist b z i = P.w * backOut P.dist b z m i + (if i = 0 then z-P.w*m else 0) := by
  by_cases e : i = 0
  · subst i
    simp [backOut,frontOut,pp,mm,coeff_zero,hm]
  · obtain ⟨q,v⟩ := child_balance P.dist b e
    rw [P.weight] at q
    simp only [frontOut,backOut,if_neg e,add_zero,q]
    exact ⟨mul_nonneg hz v,by ring⟩

theorem attain {allowed : List ℕ → Prop} (s : List ℕ) (ok : allowed s) {p m : ℝ}
    (hm : 0 ≤ m) (h : (schedule s).w*m ≤ p) :
    Test base allowed p m (p/(schedule s).w-m) := by
  induction s generalizing p m allowed with
  | nil =>
    simp only [schedule,base,one_mul,div_one] at h ⊢
    exact .stop ok hm (sub_nonneg.mpr h) (by simp)
  | cons b s ih =>
    let P := schedule s
    have pw : 0 < P.w := lt_of_lt_of_le zero_lt_one P.ge
    have dm : 0 < P.dist.M b := lt_of_lt_of_le (by positivity : (0:ℝ)<3^b) (P.dist.m_lower _)
    let z := p/P.dist.M b
    have l : P.w*m ≤ z := (le_div_iff₀ dm).mpr (by
      change P.w * P.dist.M b * m ≤ p at h
      linarith only [h])
    have hz := (mul_nonneg pw.le hm).trans l
    let e := fun i : Idx b => if i=0 then z/P.w-m else 0
    have child (i : Idx b) : Test base (fun t => allowed (b::t)) (frontOut P.dist b z i)
        (backOut P.dist b z m i) (e i) := by
      obtain ⟨v,q⟩ := balance P b hz hm i
      have y : P.w * backOut P.dist b z m i ≤ frontOut P.dist b z i := by
        rw [q];apply le_add_of_nonneg_right;split <;> linarith
      have g := ih (allowed:=fun t => allowed (b::t)) ok v y
      have a : e i = frontOut P.dist b z i/P.w-backOut P.dist b z m i := by
        rw [q];unfold e;split <;> field_simp <;> ring
      rw [a];exact g
    have r := Test.call (allowed:=allowed) (construction P.dist b hz hm) child
    rw [(sums P.dist b z m).1,(sums P.dist b z m).2,show z*P.dist.M b=p from div_mul_cancel₀ _ dm.ne',
      show ∑ i, e i = z/P.w-m by simp [e]] at r
    have a : p/(schedule (b::s)).w = z/P.w := by
      change p/(P.w*P.dist.M b) = (p/P.dist.M b)/P.w
      simp only [div_eq_mul_inv,mul_inv_rev];ring
    rw [a];exact r

theorem exact_schedule (s : List ℕ) : IsLeast {e | Test base (· = s) 1 0 e} (1/(schedule s).w) := by
  refine ⟨?_,fun _ h => fixed_schedule h⟩
  simpa using attain (allowed:=(· = s)) s rfl (m:=0) (p:=1) le_rfl (by simp)

end Quantum.Spin.Batch

end

/-! ## Four -/

noncomputable section
open Real Set Finset
namespace Quantum.Spin.Batch

theorem recurrence (D : Law) (b : ℕ) : D.M b = (1-D.r)*3^b + D.r *
    ∑ i : Fin (b+1), (2:ℝ)^(b-i.val) * ((b.choose i.val:ℝ)*D.M i.val) := by
  have h := D.shift (f:=fun n => (3+2*(n:ℝ))^b) b (fun _ => ⟨by positivity,le_rfl⟩)
  have e : (fun n : ℕ => (3+2*((n+1:ℕ):ℝ))^b) = (fun n : ℕ => (2+3+2*(n:ℝ))^b) := by
    funext n;push_cast;ring
  rw [e,← binomial D b (a:=3) (by norm_num)] at h
  simpa only [Nat.cast_zero,mul_zero,add_zero,Law.M,coeff,moment] using h

lemma m_two (D : Law) : D.M 2 = 2*D.W^2+4*D.W+3 := by
  have h := recurrence D 2
  norm_num [Fin.sum_univ_succ,Nat.choose,D.m0,D.m_one] at h
  have a := sub_pos.mpr D.hi
  rw [Law.W] at h ⊢
  field_simp at h ⊢
  linarith only [h]

lemma three (D : Law) (h : D.W = 3) : D.M 3 = 293 := by
  have r : D.r = 1/2 := by
    rw [Law.W,div_eq_iff (sub_pos.mpr D.hi).ne'] at h
    linarith
  have a := recurrence D 3
  norm_num [Fin.sum_univ_succ,Nat.choose,D.m0,D.m_one,m_two,h,r] at a
  linarith

theorem four_values : (schedule [4]).w = 81 ∧ (schedule [1,3]).w = 783 ∧
    (schedule [2,2]).w = 1809 ∧ (schedule [3,1]).w = 879 ∧
    (schedule (List.replicate 4 1)).w = 65535 := by
  refine ⟨by norm_num [parallel],?_,?_,?_,by norm_num [single_calls]⟩
  · change ((schedule [3]).add 1).w = _
    rw [single_step,parallel];norm_num
  · change (schedule [2]).w * (schedule [2]).dist.M 2 = _
    rw [m_two,Price.weight,parallel];norm_num
  · change (schedule [1]).w * (schedule [1]).dist.M 3 = _
    rw [three _ (by rw [Price.weight,parallel];norm_num),parallel];norm_num

def at_most_two (s : List ℕ) := s = [4] ∨ s = [1,3] ∨ s = [2,2] ∨ s = [3,1]

theorem one_feedback : IsLeast {e | Test base at_most_two 1 0 e} (1/1809) := by
  obtain ⟨a,b,c,d,_⟩ := four_values
  constructor
  · have h := attain (allowed:=at_most_two) [2,2] (Or.inr (Or.inr (Or.inl rfl))) (m:=0) (p:=1)
      le_rfl (by simp)
    simpa only [c,sub_zero,Set.mem_ofPred_eq] using h
  · intro e h
    obtain ⟨s,hs,w⟩ := Test.abstention h
    rcases hs with rfl|rfl|rfl|rfl <;> apply le_trans _ w <;> norm_num [a,b,c,d]

end Quantum.Spin.Batch

end
