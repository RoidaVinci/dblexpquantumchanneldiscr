import Quantum.Spin.Batches.Error

/-! # Optimizing the schedule and bounding the remainder -/

/-! ## Growth -/

noncomputable section
open Real Set Finset
namespace Quantum.Spin.Batch

theorem moment_upper (P : Price) (b : ℕ) : P.dist.M b ≤ (b.factorial:ℝ)*(3*((P.w+1)/2))^b := by
  let D := P.dist
  have t := (hasSum_choose_mul_geometric_of_norm_lt_one b D.norm_lt).mul_left
    ((3:ℝ)^b*b.factorial)
  have k (n : ℕ) : (3+2*(n:ℝ))^b * D.r^n ≤
      3^b*b.factorial * (((n+b).choose b:ℝ)*D.r^n) := by
    have m := Nat.pow_succ_le_ascFactorial (n+1) b
    rw [Nat.ascFactorial_eq_factorial_mul_choose] at m
    have r : ((n:ℝ)+1)^b ≤ b.factorial*((n+b).choose b:ℝ) := by exact_mod_cast m
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg D.lo _)
    refine (pow_le_pow_left₀ (by positivity) (show 3+2*(n:ℝ) ≤ 3*(n+1) by linarith [(Nat.cast_nonneg (α:=ℝ) n)]) b).trans ?_
    rw [mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left r (by positivity)
  have g := Summable.tsum_le_tsum k (D.series (f:=fun n => (3+2*(n:ℝ))^b) b
    (fun _ => ⟨by positivity,le_rfl⟩)) t.summable
  rw [t.tsum_eq] at g
  apply (mul_le_mul_of_nonneg_left g (sub_pos.mpr D.hi).le).trans_eq
  have a : 0 < 1-D.r := sub_pos.mpr D.hi
  have e : (P.w+1)/2 = 1/(1-D.r) := by
    rw [← P.weight,Law.W];change ((1+D.r)/(1-D.r)+1)/2 = _;field_simp;ring
  rw [e,pow_succ];field_simp
  rw [← mul_pow,mul_div_cancel₀ _ a.ne']

theorem moment_lower (P : Price) (b : ℕ) : P.w^b ≤ P.dist.M b := by
  by_cases hw : P.w ≤ 3
  · exact (pow_le_pow_left₀ (zero_le_one.trans P.ge) hw b).trans (P.dist.m_lower _)
  induction b with
  | zero => simp [Law.m0]
  | succ b ih =>
    by_cases hb : b=0
    · subst b; simp [Law.m_one,P.weight]
    have k : (2:ℝ) ≤ (b+1:ℕ) := by exact_mod_cast (show 2 ≤ b+1 by omega)
    have g : 2*((b+1:ℕ):ℝ)*P.dist.M b ≤ lowerTerms P (b+1) := by
      let i : Fin (b+1) := Fin.last b
      unfold lowerTerms
      apply le_trans _ (single_le_sum (f:=fun i : Fin (b+1) => (2:ℝ)^(b+1-i.val)*
          (((b+1).choose i.val:ℝ)*P.dist.M i.val)) (fun j _ => by
          have := zero_le_one.trans (mpos P j.val);positivity) (mem_univ i))
      simp [i,mul_assoc]
    rw [triangular P (b+1),pow_succ,mul_comm]
    apply (mul_le_mul_of_nonneg_left ih (zero_le_one.trans P.ge)).trans
    apply le_add_of_nonneg_of_le (by positivity)
    have q : P.w ≤ (P.w-1)*(↑(b+1:ℕ):ℝ) := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right q (zero_le_one.trans (mpos P b)),
      mul_le_mul_of_nonneg_left g (sub_nonneg.mpr P.ge)]

lemma log_step (P : Price) {b n : ℕ} (hb : 1 ≤ b) (h : b ≤ n) :
    (b:ℝ)*Real.log P.w ≤ Real.log (P.add b).w ∧
    Real.log (P.add b).w ≤ (b+1:ℝ)*Real.log P.w+b*Real.log (3*n) := by
  have n0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have pw := lt_of_lt_of_le zero_lt_one P.ge
  have pm := lt_of_lt_of_le zero_lt_one (mpos P b)
  have e : Real.log (P.add b).w = Real.log P.w + Real.log (P.dist.M b) := Real.log_mul pw.ne' pm.ne'
  rw [e]
  constructor
  · have k := Real.log_le_log (pow_pos pw b) (moment_lower P b)
    rw [Real.log_pow] at k;linarith only [k,Real.log_nonneg P.ge]
  · have f : (b.factorial:ℝ) ≤ (n:ℝ)^b := by exact_mod_cast b.factorial_le_pow.trans (Nat.pow_le_pow_left h b)
    have g : P.dist.M b ≤ (P.w*(3*n))^b := by
      apply (moment_upper P b).trans
      have l := mul_le_mul f (pow_le_pow_left₀ (by positivity) (show 3*((P.w+1)/2) ≤ 3*P.w by linarith [P.ge]) b)
        (by positivity) (by positivity)
      rw [← mul_pow] at l
      exact l.trans_eq (by congr 1;ring)
    have z := Real.log_le_log pm g
    rw [Real.log_pow,Real.log_mul pw.ne' (by positivity)] at z
    linarith only [z]

def rem (n k : ℕ) := 2*(k:ℝ)*(2*n:ℝ)^(k-1)*Real.log (3*n)

lemma prod_upper (s : List ℕ) {n : ℕ} (h : s.sum ≤ n) : (s.prod:ℝ) ≤ (n:ℝ)^s.length := by
  suffices s.prod ≤ n^s.length by exact_mod_cast this
  induction s with
  | nil => simp
  | cons b s ih =>
    rw [List.sum_cons] at h
    rw [List.prod_cons,List.length_cons,pow_succ']
    exact Nat.mul_le_mul (by omega) (ih (by omega))

lemma log3pos : 0 < Real.log 3 := Real.log_pos (by norm_num)

lemma rem_pos {n : ℕ} (hn : 1 ≤ n) (k : ℕ) : 0 ≤ rem n k := by
  have h : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have l : 0 ≤ Real.log (3*n) := Real.log_nonneg (by linarith)
  unfold rem; positivity

theorem telescope (s : List ℕ) {n : ℕ} (h : s.sum ≤ n) (good : ∀ i ∈ s, 1 ≤ i) (ne : s ≠ []) :
    Real.log 3 * s.prod ≤ Real.log (schedule s).w ∧
    Real.log (schedule s).w ≤ Real.log 3 * s.prod + rem n s.length := by
  induction s with
  | nil => contradiction
  | cons b s ih =>
    have hb := good b (by simp)
    rw [List.sum_cons] at h
    have hn : 1 ≤ n := by omega
    have nr : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    have br : (b:ℝ) ≤ n := by exact_mod_cast (show b ≤ n by omega)
    by_cases hs : s = []
    · subst s
      rw [parallel,Real.log_pow,List.prod_singleton,List.length_singleton,mul_comm]
      exact ⟨le_rfl,le_add_of_nonneg_right (rem_pos hn _)⟩
    obtain ⟨lo,hi⟩ := ih (by omega) (fun i hi => good i (List.mem_cons_of_mem _ hi)) hs
    obtain ⟨l,u⟩ := log_step (schedule s) hb (show b ≤ n by omega)
    rw [schedule,List.prod_cons,Nat.cast_mul,List.length_cons]
    refine ⟨le_trans (by linarith only [mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg (α:=ℝ) b)]) l,?_⟩
    have c : Real.log 3 ≤ Real.log (3*n) := Real.log_le_log (by norm_num) (by linarith)
    have d := log3pos.le.trans c
    have m := mul_le_mul_of_nonneg_left hi (show (0:ℝ) ≤ b+1 by positivity)
    have r : (s.prod:ℝ) ≤ (2*n:ℝ)^s.length := (prod_upper s (show s.sum ≤ n by omega)).trans
      (pow_le_pow_left₀ (by positivity) (by linarith) _)
    have t : 1 ≤ s.length := List.length_pos_iff.mpr hs
    have e : (b:ℝ) ≤ (2*n:ℝ)^s.length := br.trans ((show (n:ℝ) ≤ (2*n:ℝ)^1 by simp;linarith).trans
      (pow_le_pow_right₀ (by linarith) t))
    have z : ((b:ℝ)+1)*rem n s.length ≤ 2*s.length*(2*n:ℝ)^s.length*Real.log (3*n) := by
      apply le_trans (mul_le_mul_of_nonneg_right (show (b:ℝ)+1 ≤ 2*n by linarith) (rem_pos hn _))
      rw [rem,show (2*n:ℝ)^s.length = 2*n*(2*n:ℝ)^(s.length-1) by
        rw [← pow_succ',Nat.sub_add_cancel t]]
      exact le_of_eq (by ring)
    have y := mul_le_mul c r (by positivity) d
    simp only [rem,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one] at z m ⊢
    linarith only [m,u,z,y,mul_le_mul_of_nonneg_right e d]

end Quantum.Spin.Batch

end

/-! ## Schedules -/

noncomputable section
open Real Set Finset
namespace Quantum.Spin.Batch

lemma log_product (s : List ℕ) (good : ∀ i ∈ s, 1 ≤ i) {t : ℝ} (ht : 0 < t) :
    0 < (s.prod:ℝ) ∧ Real.log s.prod ≤ s.sum/t - s.length + s.length*Real.log t := by
  induction s with
  | nil => simp
  | cons b s ih =>
    obtain ⟨a,h⟩ := ih (fun i hi => good i (List.mem_cons_of_mem _ hi))
    have hb : 0 < (b:ℝ) := by exact_mod_cast good b (by simp)
    have v := Real.log_le_sub_one_of_pos (div_pos hb ht)
    rw [Real.log_div hb.ne' ht.ne'] at v
    simp only [List.prod_cons,List.sum_cons,List.length_cons,Nat.cast_mul,Nat.cast_add,Nat.cast_succ]
    rw [Real.log_mul hb.ne' a.ne',add_div]
    exact ⟨mul_pos hb a,by linarith only [h,v]⟩

lemma amgm (s : List ℕ) {n k : ℕ} (hk : 1 ≤ k) (hn : k ≤ n) (sum : s.sum=n)
    (len : s.length=k) (good : ∀ i ∈ s, 1 ≤ i) : (s.prod:ℝ) ≤ ((n:ℝ)/k)^k := by
  have k0 : (0:ℝ) < k := by exact_mod_cast hk
  have n0 : (0:ℝ) < n := by exact_mod_cast hk.trans hn
  obtain ⟨a,h⟩ := log_product s good (div_pos n0 k0)
  rw [sum,len,show (n:ℝ)/(n/k) = k by field_simp,sub_self,zero_add] at h
  rw [← Real.log_le_log_iff a (by positivity),Real.log_pow];exact h

def budget (n k : ℕ) (s : List ℕ) := valid n s ∧ s.length ≤ k

def equalized (n k : ℕ) := (n/k+n%k) :: List.replicate (k-1) (n/k)

lemma balanced_size {n k : ℕ} (hk : 1 ≤ k) (hn : k ≤ n) :
    budget n k (equalized n k) ∧ (equalized n k).length = k ∧
    ((n/k:ℕ):ℝ)^k ≤ ((equalized n k).prod:ℝ) := by
  have m : 1 ≤ n/k := (Nat.le_div_iff_mul_le hk).mpr (by simpa)
  have a : (equalized n k).length = k := by simp [equalized,Nat.sub_add_cancel hk]
  refine ⟨⟨⟨?_,?_⟩,a.le⟩,a,?_⟩
  · simp only [equalized,List.sum_cons,List.sum_replicate,smul_eq_mul]
    have eq := Nat.mod_add_div n k
    rw [Nat.sub_mul,one_mul]
    have g := Nat.mul_le_mul_right (n/k) hk
    rw [one_mul] at g;omega
  · intro i hi
    simp only [equalized,List.mem_cons,List.mem_replicate] at hi
    rcases hi with rfl|⟨_,rfl⟩ <;> omega
  · rw [equalized,List.prod_cons,List.prod_replicate,Nat.cast_mul,Nat.cast_pow]
    conv => lhs; rw [← Nat.sub_add_cancel hk,pow_succ']
    rw [Nat.sub_add_cancel hk]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right (n/k) (n%k)) (by positivity)

lemma rounding {n k : ℕ} (hk : 1 ≤ k) (hn : k ≤ n) :
    ((n:ℝ)/k)^k ≤ ((n/k:ℕ):ℝ)^k + k*(n:ℝ)^(k-1) := by
  let t := (n:ℝ)/k
  let m := ((n/k:ℕ):ℝ)
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have k0 := lt_of_lt_of_le zero_lt_one k1
  have n0 : (0:ℝ) < n := by exact_mod_cast hk.trans hn
  have t0 : 0 < t := by unfold t;positivity
  have m0 : 0 ≤ m := by unfold m;positivity
  have a : t ≤ m+1 := by
    apply (div_le_iff₀ k0).mpr
    unfold m
    exact_mod_cast (show n ≤ (n/k+1)*k by
      have q := Nat.mod_add_div n k
      have g := Nat.mod_lt n hk
      rw [Nat.add_mul,Nat.mul_comm (n/k),one_mul];omega)
  have v := one_add_mul_le_pow (show -2 ≤ m/t-1 by linarith [div_nonneg m0 t0.le]) k
  rw [add_sub_cancel,div_pow] at v
  have w := mul_le_mul_of_nonneg_right v (pow_pos t0 k).le
  rw [div_mul_cancel₀ _ (pow_pos t0 k).ne'] at w
  have h : t ≤ n := div_le_self n0.le k1
  have z := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ t0.le h (k-1)) k0.le
  have y := mul_le_mul_of_nonneg_right a (show 0 ≤ (k:ℝ)*t^(k-1) by positivity)
  have e : t^k = t^(k-1)*t := by rw [← pow_succ,Nat.sub_add_cancel hk]
  have l : (m/t)*t^k = m*t^(k-1) := by rw [e];field_simp
  change t^k ≤ m^k + _
  linarith only [w,y,z,congrArg (fun x => (k:ℝ)*x) l,congrArg (fun x => (k:ℝ)*x) e]

lemma finite_schedules (n k : ℕ) : Set.Finite {s : List ℕ | s.sum ≤ n ∧ s.length ≤ k} := by
  induction k with
  | zero =>
    apply (Set.finite_singleton ([] : List ℕ)).subset
    intro s h
    exact List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h.2)
  | succ k ih =>
    have z := ((Set.finite_Iic n).prod ih).image (fun p : ℕ × List ℕ => p.1 :: p.2)
    apply (z.insert []).subset
    intro s h
    cases s with
    | nil => exact Set.mem_insert _ _
    | cons b s =>
      obtain ⟨a,l⟩ := h
      rw [List.sum_cons] at a
      rw [List.length_cons] at l
      exact Set.mem_insert_of_mem _ ⟨(b,s),⟨show b ≤ n by omega,show s.sum ≤ n ∧ s.length ≤ k by omega⟩,rfl⟩

theorem best_schedule {n k : ℕ} (hk : 1 ≤ k) (hn : k ≤ n) :
    ∃ s, budget n k s ∧ ∀ t, budget n k t → (schedule t).w ≤ (schedule s).w := by
  classical
  have f : Set.Finite {s | budget n k s} := (finite_schedules n k).subset
    (fun _ h => ⟨h.1.1.le,h.2⟩)
  have m : (equalized n k) ∈ f.toFinset := f.mem_toFinset.mpr (balanced_size hk hn).1
  obtain ⟨s,a,b⟩ := exists_max_image f.toFinset (fun t => (schedule t).w) ⟨_,m⟩
  exact ⟨s,f.mem_toFinset.mp a,fun t ht => b t (f.mem_toFinset.mpr ht)⟩

def optimalAbstention (allowed : List ℕ → Prop) := sInf {e : ℝ | Test base allowed 1 0 e}

theorem best_abstention {allowed : List ℕ → Prop} {s : List ℕ} (ok : allowed s)
    (best : ∀ t, allowed t → (schedule t).w ≤ (schedule s).w) :
    optimalAbstention allowed = 1/(schedule s).w := by
  have a : IsLeast {e : ℝ | Test base allowed 1 0 e} (1/(schedule s).w) := by
    refine ⟨by simpa using attain (p:=1) (m:=0) s ok le_rfl (by simp),?_⟩
    intro x h
    obtain ⟨t,g,q⟩ := Test.abstention h
    exact (one_div_le_one_div_of_le (lt_of_lt_of_le zero_lt_one (schedule t).ge) (best _ g)).trans q
  exact a.csInf_eq

end Quantum.Spin.Batch

end

/-! ## Asymptotic -/

noncomputable section
open Real Set Finset
namespace Quantum.Spin.Batch

def lead (n k : ℕ) := Real.log 3*((n:ℝ)/k)^k
def scale (n k : ℕ) := (n:ℝ)^(k-1)*Real.log (3*n)
def constant (k : ℕ) := 2*(k:ℝ)*2^(k-1)+k+6

lemma growth_bounds {n k : ℕ} (hk : 2 ≤ k) (hn : k ≤ n) :
    0 ≤ scale n k ∧ Real.log 3*(n:ℝ)^(k-1) ≤ scale n k ∧
      ((n:ℝ)+4)*Real.log 2 ≤ 5*scale n k := by
  have nr : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have c := Real.log_le_log (by norm_num : (0:ℝ)<3) (show 3 ≤ 3*(n:ℝ) by linarith)
  have d := log3pos.le.trans c
  have a : (n:ℝ) ≤ (n:ℝ)^(k-1) := by simpa using pow_le_pow_right₀ nr (show 1 ≤ k-1 by omega)
  unfold scale
  refine ⟨by positivity,?_,?_⟩
  · rw [mul_comm];exact mul_le_mul_of_nonneg_left c (by positivity)
  · have e := Real.log_le_log (by norm_num : (0:ℝ)<2) (show 2 ≤ 3*(n:ℝ) by linarith)
    linarith only [mul_le_mul_of_nonneg_left e (by positivity : (0:ℝ) ≤ n+4),
      mul_le_mul_of_nonneg_right (show (n:ℝ)+4 ≤ 5*n^(k-1) by linarith) d]

lemma rem_le {n k j : ℕ} (hn : 1 ≤ n) (hj : j ≤ k) :
    rem n j ≤ (2*(k:ℝ)*2^(k-1))*scale n k := by
  have u : (1:ℝ) ≤ n := by exact_mod_cast hn
  have v := Real.log_nonneg (show 1 ≤ 3*(n:ℝ) by linarith)
  have a := pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ 2*n) (Nat.sub_le_sub_right hj 1)
  have l := mul_le_mul_of_nonneg_right (mul_le_mul (show 2*(j:ℝ) ≤ 2*k by gcongr) a
    (by positivity) (by positivity)) v
  refine l.trans_eq ?_
  unfold scale;rw [mul_pow];ring

lemma leading_upper {n k : ℕ} (hk : 2 ≤ k) (hn : k ≤ n) (s : List ℕ) (h : budget n k s) :
    Real.log (schedule s).w ≤ lead n k + (2*(k:ℝ)*2^(k-1)+1)*scale n k := by
  obtain ⟨⟨sum,g⟩,l⟩ := h
  have nn : 1 ≤ n := by omega
  have ne : s ≠ [] := by intro h;subst s;simp at sum;omega
  have v := (telescope s sum.le g ne).2
  have r := rem_le nn l
  obtain ⟨a,b,_⟩ := growth_bounds hk hn
  rcases l.eq_or_lt with e|e
  · have m := mul_le_mul_of_nonneg_left (amgm s (by omega) hn sum e g) log3pos.le
    unfold lead;linarith only [v,r,m,a]
  · have m := (prod_upper s sum.le).trans (pow_le_pow_right₀ (by exact_mod_cast nn : (1:ℝ) ≤ n)
      (show s.length ≤ k-1 by omega))
    have p : 0 ≤ lead n k := mul_nonneg log3pos.le (by positivity)
    linarith only [v,r,b,p,mul_le_mul_of_nonneg_left m log3pos.le]

lemma leading_lower {n k : ℕ} (hk : 2 ≤ k) (hn : k ≤ n) {s : List ℕ}
    (best : ∀ t, budget n k t → (schedule t).w ≤ (schedule s).w) :
    lead n k ≤ Real.log (schedule s).w + k*scale n k := by
  have kp : 1 ≤ k := by omega
  obtain ⟨g,_,z⟩ := balanced_size kp hn
  have l := (telescope _ g.1.1.le g.1.2 (by simp [equalized])).1
  have m := Real.log_le_log (lt_of_lt_of_le zero_lt_one (schedule _).ge) (best _ g)
  have t := (growth_bounds hk hn).2.1
  have u := mul_le_mul_of_nonneg_left t (Nat.cast_nonneg (α:=ℝ) k)
  unfold lead
  linarith only [l,m,u,mul_le_mul_of_nonneg_left z log3pos.le,
    mul_le_mul_of_nonneg_left (rounding kp hn) log3pos.le]

lemma log_interval {n k : ℕ} (hk : 2 ≤ k) (hn : k ≤ n) {s : List ℕ} (ok : budget n k s)
    (best : ∀ t, budget n k t → (schedule t).w ≤ (schedule s).w) {R : ℝ}
    (lo : (1/(schedule s).w)/2^(n+4) ≤ R) (hi : R ≤ 1/(schedule s).w) :
    0 < R ∧ |-Real.log R - lead n k| ≤ constant k * scale n k := by
  have pw := lt_of_lt_of_le zero_lt_one (schedule s).ge
  have h : 0 < (1/(schedule s).w)/2^(n+4) := by positivity
  have pos := h.trans_le lo
  have a := Real.log_le_log h lo
  have b := Real.log_le_log pos hi
  rw [Real.log_div (by positivity) (by positivity),Real.log_pow,one_div,Real.log_inv] at a
  rw [one_div,Real.log_inv] at b
  push_cast at a
  obtain ⟨z,_,g⟩ := growth_bounds hk hn
  have q := leading_lower hk hn best
  have v := leading_upper hk hn s ok
  have c : 0 ≤ 2*(k:ℝ)*2^(k-1)*scale n k := by positivity
  have d : 0 ≤ (k:ℝ)*scale n k := by positivity
  refine ⟨pos,abs_le.mpr ?_⟩
  unfold constant
  constructor <;> linarith only [a,b,g,z,q,v,c,d]

/-- A finite bound uniform in the call budget, for the two infima over
outcome-dependent schedules with at most k batches. -/
theorem batch_law {n k : ℕ} (hk : 2 ≤ k) (hn : k ≤ n) :
    ∀ R ∈ ({optimalAbstention (budget n k),optimalError (budget n k)} : Set ℝ),
      0 < R ∧ |-Real.log R - lead n k| ≤ constant k * scale n k := by
  obtain ⟨s,ok,best⟩ := best_schedule (by omega) hn
  have pw := lt_of_lt_of_le zero_lt_one (schedule s).ge
  have a := error_interval (fun _ h => h.1) ok best
  intro R hr
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hr
  rcases hr with rfl|rfl
  · rw [best_abstention ok best]
    exact log_interval hk hn ok best (div_le_self (by positivity) (one_le_pow₀ (by norm_num))) le_rfl
  · exact log_interval hk hn ok best a.1 (a.2.trans (div_le_self (by positivity) (by norm_num)))

end Quantum.Spin.Batch

end
