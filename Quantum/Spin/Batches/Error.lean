import Quantum.Spin.Batches.Construction
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # From abstention to discrimination error -/

/-! ## Perturb -/

noncomputable section
open Real Set Finset
namespace Quantum.Spin.Batch

def lowerTerms (P : Price) (b : ℕ) :=
  ∑ i : Fin b, (2:ℝ)^(b-i.val)*((b.choose i.val:ℝ)*P.dist.M i.val)

theorem triangular (P : Price) (b : ℕ) :
    P.dist.M b = 3^b + (P.w-1)/2 * lowerTerms P b := by
  have h := recurrence P.dist b
  rw [Fin.sum_univ_castSucc] at h
  simp only [Fin.val_castSucc,Fin.val_last,tsub_self,pow_zero,Nat.choose_self,Nat.cast_one,one_mul] at h
  have a : 0 < 1-P.dist.r := sub_pos.mpr P.dist.hi
  rw [← P.weight,Law.W]
  unfold lowerTerms
  field_simp
  simp only [mul_assoc] at h ⊢
  linarith only [h]

lemma mpos (P : Price) (b : ℕ) : 1 ≤ P.dist.M b :=
  (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3)).trans (P.dist.m_lower _)

lemma lpos (P : Price) (b : ℕ) : 0 ≤ lowerTerms P b := by
  apply sum_nonneg; intro i _
  have h := zero_le_one.trans (mpos P i.val)
  positivity

theorem perturb_moment (P Q : Price) {a : ℝ} (ha : 1 ≤ a) (h : Q.w-1 ≤ a*(P.w-1))
    (b : ℕ) : Q.dist.M b-1 ≤ a^b*(P.dist.M b-1) := by
  have a0 := zero_le_one.trans ha
  induction b using Nat.strong_induction_on with
  | h b ih =>
    cases b with
    | zero => simp [Law.m0]
    | succ b =>
      have l : lowerTerms Q (b+1) ≤ a^b*lowerTerms P (b+1) := by
        rw [lowerTerms,lowerTerms,mul_sum]
        apply sum_le_sum;intro i _
        have u := ih i.val i.isLt
        have v := pow_le_pow_right₀ ha (show i.val ≤ b by omega)
        have t := mul_le_mul_of_nonneg_right v (sub_nonneg.mpr (mpos P i.val))
        have r : Q.dist.M i.val ≤ a^b * P.dist.M i.val := by linarith only [u,t,one_le_pow₀ (n:=b) ha]
        have g := mul_le_mul_of_nonneg_left r (show 0 ≤ (2:ℝ)^(b+1-i.val)*(b.succ.choose i.val:ℝ) by positivity)
        linarith only [g]
      have q := mul_le_mul h l (lpos _ _) (mul_nonneg a0 (sub_nonneg.mpr P.ge))
      rw [triangular Q,triangular P]
      have e := mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (n:=b+1) ha))
        (sub_nonneg.mpr (one_le_pow₀ (n:=b+1) (show (1:ℝ) ≤ 3 by norm_num)))
      rw [pow_succ a] at e ⊢
      linarith only [q,e]

theorem perturb_step (P Q : Price) {a : ℝ} (ha : 1 ≤ a) (h : Q.w-1 ≤ a*(P.w-1)) (b : ℕ) :
    (Q.add b).w-1 ≤ a^(b+1)*((P.add b).w-1) := by
  have u := perturb_moment P Q ha h b
  have v : Q.dist.M b ≤ a^b * P.dist.M b := by linarith only [u,one_le_pow₀ (n:=b) ha]
  have q := mul_le_mul h v (zero_le_one.trans (mpos _ _))
    (mul_nonneg (zero_le_one.trans ha) (sub_nonneg.mpr P.ge))
  have m := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha (Nat.le_succ b)) (sub_nonneg.mpr (mpos P b))
  rw [pow_succ] at m
  simp only [Price.add,pow_succ]
  linarith only [u,q,m]

def tilted (e : ℝ) (he : 0 ≤ e) : Price := ⟨1+2*e,by linarith⟩

lemma small_moment (D : Law) (b : ℕ) {u : ℝ} (hu : u < 1) (h : (2:ℝ)^b * D.r ≤ u) :
    D.M b ≤ 3^b / (1-u) := by
  have u0 := (mul_nonneg (show (0:ℝ) ≤ 2^b by positivity) D.lo).trans h
  let f (n : ℕ) := (3+2*(n:ℝ))^b * D.r^n
  have a (n : ℕ) : 3+2*(n:ℝ) ≤ 3*2^n := by
    have k : (n:ℝ)+1 ≤ 2^n := by exact_mod_cast n.lt_two_pow_self.succ_le
    linarith only [k,Nat.cast_nonneg (α:=ℝ) n]
  have le (n : ℕ) : f n ≤ 3^b * u^n := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (a n) b) (pow_nonneg D.lo n)).trans ?_
    rw [mul_pow,← pow_mul,mul_comm n,pow_mul,mul_assoc,← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by have := D.lo; positivity) h n) (by positivity)
  have l := Summable.tsum_le_tsum le (D.series (f:=fun n => (3+2*(n:ℝ))^b) b
    (fun _ => ⟨by positivity,le_rfl⟩)) ((summable_geometric_of_lt_one u0 hu).mul_left ((3:ℝ)^b))
  rw [tsum_mul_left,tsum_geometric_of_lt_one u0 hu,← div_eq_mul_inv] at l
  exact le_trans (mul_le_of_le_one_left (tsum_nonneg (g:=f) (fun n => by unfold f; have := D.lo; positivity))
    (sub_le_self _ D.lo)) l

lemma first_shift {e : ℝ} (he : 0 ≤ e) (j : ℕ) (hj : 1 ≤ j) (h : e*2^j ≤ 1/8) :
    ((tilted e he).add j).w-1 ≤ (1+36/7*(e*2^j))*(3^j-1) := by
  let u := e*2^j
  have eu : e ≤ u := le_mul_of_one_le_right he (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
  have u0 := he.trans eu
  have hu : u ≤ 1/8 := h
  have z : (tilted e he).dist.r ≤ e := by
    change (1+2*e-1)/(1+2*e+1) ≤ e
    rw [div_le_iff₀ (by linarith : 0 < 1+2*e+1)];nlinarith
  have g := small_moment (tilted e he).dist j (show u < 1 by linarith)
    ((mul_le_mul_of_nonneg_left z (by positivity : (0:ℝ) ≤ 2^j)).trans_eq (mul_comm _ _))
  have k : (3:ℝ) ≤ 3^j := by simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ 3 by norm_num) hj
  change (1+2*e)*(tilted e he).dist.M j - 1 ≤ (1+36/7*u)*(3^j-1)
  apply sub_le_iff_le_add.mpr
  apply (mul_le_mul (show 1+2*e ≤ 1+2*u by linarith) g (zero_le_one.trans (mpos _ _)) (by positivity)).trans
  rw [← mul_div_assoc,div_le_iff₀ (by linarith : 0 < 1-u)]
  have m := mul_nonneg (mul_nonneg u0 (show 0 ≤ 1/8-u by linarith)) (sub_nonneg.mpr k)
  nlinarith only [m,mul_nonneg u0 (show 0 ≤ 1/8-u by linarith),mul_nonneg u0 (sub_nonneg.mpr k)]

def shiftFactor (e : ℝ) (n : ℕ) := Real.exp (36/7*(e*2^n))

lemma shift_chain {e : ℝ} (he : 0 ≤ e) (b n : ℕ) :
    (shiftFactor e n)^(b+1) ≤ shiftFactor e (b+n) := by
  unfold shiftFactor
  rw [← Real.exp_nat_mul,Real.exp_le_exp,pow_add]
  have k : ((b+1:ℕ):ℝ) ≤ 2^b := by exact_mod_cast b.lt_two_pow_self.succ_le
  linarith only [mul_le_mul_of_nonneg_right k (show 0 ≤ 36/7*(e*2^n) by positivity)]

theorem perturb_schedule {e : ℝ} (he : 0 ≤ e) (s : List ℕ) (good : ∀ i ∈ s, 1 ≤ i)
    (hs : s ≠ []) (h : e*2^s.sum ≤ 1/8) :
    (back (tilted e he) s).w-1 ≤ shiftFactor e s.sum * ((schedule s).w-1) := by
  induction s with
  | nil => contradiction
  | cons b s ih =>
    by_cases t : s = []
    · subst s
      rw [List.sum_singleton,parallel,back,back]
      rw [List.sum_singleton] at h
      refine (first_shift he b (good b (by simp)) h).trans ?_
      have v : 1+36/7*(e*2^b) ≤ shiftFactor e b := by
        rw [add_comm]; exact Real.add_one_le_exp _
      exact mul_le_mul_of_nonneg_right v (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))
    · rw [List.sum_cons] at h ⊢
      have hh := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
        (Nat.le_add_left s.sum b)) he).trans h
      have g := ih (fun i hi => good i (List.mem_cons_of_mem _ hi)) t hh
      have a : 1 ≤ shiftFactor e s.sum := Real.one_le_exp_iff.mpr (by positivity)
      rw [back,schedule]
      exact (perturb_step _ _ a g b).trans (mul_le_mul_of_nonneg_right (shift_chain he _ _)
        (sub_nonneg.mpr ((schedule s).add b).ge))

theorem less_than_twice {e : ℝ} (he : 0 ≤ e) (s : List ℕ) (good : ∀ i ∈ s, 1 ≤ i)
    (h : e*2^s.sum ≤ 1/8) : (back (tilted e he) s).w ≤ 2*(schedule s).w := by
  by_cases hs : s = []
  · subst s; simp only [List.sum_nil,pow_zero,mul_one] at h
    change 1+2*e ≤ 2*1;linarith
  have a : shiftFactor e s.sum ≤ 2 := by
    rw [shiftFactor,← Real.le_log_iff_exp_le (by norm_num : (0:ℝ) < 2)]
    linarith only [h,Real.log_two_gt_d9]
  have g := (perturb_schedule he s good hs h).trans
    (mul_le_mul_of_nonneg_right a (sub_nonneg.mpr (schedule s).ge))
  linarith only [g]

end Quantum.Spin.Batch

end

/-! ## Batch Error -/

noncomputable section
open Real Finset
namespace Quantum.Spin.Batch

/-- Half-sum and half-difference masses and sum of conditional errors.
The terminal inequality is the pure-state bound of `Spin.read_lower`. -/
inductive Errors : (List ℕ → Prop) → ℝ → ℝ → ℝ → Prop
  | stop {allowed : List ℕ → Prop} {p m e : ℝ} (ok : allowed []) (hp : 0 ≤ p) (hm : 0 ≤ m)
      (err : (√p-√m)^2 ≤ e) : Errors allowed p m e
  | sum {allowed : List ℕ → Prop} {p m e p' m' e' : ℝ}
      (left : Errors allowed p m e) (right : Errors allowed p' m' e') :
      Errors allowed (p+p') (m+m') (e+e')
  | call {allowed : List ℕ → Prop} {I J : Type} [Fintype I] [Fintype J] [Nonempty J]
      {b : ℕ} {c a : I → ℕ} {k : J → ℕ} {x y : I → ℝ} {p m e : J → ℝ}
      (h : Block b c a k x y p m) (child : ∀ j, Errors (fun s => allowed (b::s)) (p j) (m j) (e j)) :
      Errors allowed (∑ i, x i) (∑ i, y i) (∑ j, e j)

variable {allowed : List ℕ → Prop} {p m E e : ℝ}

theorem Errors.tilt (h : Errors allowed p m E) (he : 0 < e) :
    Test (tilted e he.le) allowed p m (E/(2*e)) := by
  induction h with
  | @stop allowed p m E ok hp hm err =>
    have a : 0 < 2*e := by positivity
    have b : 0 < 1+2*e := by positivity
    have hs : 2*e/(1+2*e) ∈ Set.Ico (0:ℝ) 1 := ⟨by positivity,(div_lt_one b).mpr (by linarith)⟩
    have v := (tangent hp hm hs).trans err
    rw [show 2*e/(1+2*e)/(1-2*e/(1+2*e)) = 2*e by
      rw [show 1-2*e/(1+2*e)=1/(1+2*e) by field_simp;ring];field_simp] at v
    refine .stop ok hm (div_nonneg ((sq_nonneg _).trans err) a.le) ?_
    change p-(1+2*e)*m ≤ (1+2*e)*(E/(2*e))
    field_simp at v ⊢
    linarith only [v]
  | sum _ _ ih jh => rw [add_div];exact .sum ih jh
  | call blk _ ih => rw [sum_div];exact .call blk ih

def valid (n : ℕ) (s : List ℕ) := s.sum = n ∧ ∀ i ∈ s, 1 ≤ i

theorem Errors.comparison {n : ℕ} (h : Errors allowed 1 0 E)
    (budget : ∀ s, allowed s → valid n s) :
    ∃ s, allowed s ∧ (1/(schedule s).w)/2^(n+4) ≤ E/2 := by
  let t : ℝ := 1/(8*2^n)
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨_,a,s,hs,b⟩ := (h.tilt ht).fixed
  obtain ⟨eq,g⟩ := budget _ hs
  have z := less_than_twice ht.le s g (by rw [eq];unfold t;field_simp;exact le_rfl)
  rw [mul_zero,sub_zero] at b
  have w := b.trans (mul_le_mul_of_nonneg_right z a)
  have pw : 0 < (schedule s).w := lt_of_lt_of_le zero_lt_one (schedule s).ge
  refine ⟨s,hs,?_⟩
  unfold t at w
  rw [pow_add]
  field_simp at w ⊢
  linarith only [w]

theorem fixed_error {s : List ℕ} (good : ∀ i ∈ s, 1 ≤ i) (h : Errors (· = s) 1 0 E) :
    (1/(schedule s).w)/2^(s.sum+4) ≤ E/2 := by
  obtain ⟨_,rfl,q⟩ := h.comparison (n:=s.sum) (by rintro _ rfl; exact ⟨rfl,good⟩)
  exact q

theorem guess_on_abstention (s : List ℕ) (ok : allowed s) (hm : 0 ≤ m) (h : (schedule s).w*m ≤ p) :
    Errors allowed p m (p/(schedule s).w-m) := by
  induction s generalizing p m allowed with
  | nil =>
    simp only [schedule,base,one_mul,div_one] at h ⊢
    refine .stop ok (hm.trans h) hm ?_
    nlinarith only [Real.sq_sqrt hm,Real.sq_sqrt (hm.trans h),
      mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg m)]
  | cons b s ih =>
    let P := schedule s
    have pw : 0 < P.w := lt_of_lt_of_le zero_lt_one P.ge
    have dm : 0 < P.dist.M b := lt_of_lt_of_le zero_lt_one (mpos P b)
    let z := p/P.dist.M b
    have l : P.w*m ≤ z := (le_div_iff₀ dm).mpr (by
      change P.w * P.dist.M b * m ≤ p at h
      linarith only [h])
    have hz := (mul_nonneg pw.le hm).trans l
    let e := fun i : Idx b => if i=0 then z/P.w-m else 0
    have child (i : Idx b) : Errors (fun t => allowed (b::t)) (frontOut P.dist b z i)
        (backOut P.dist b z m i) (e i) := by
      obtain ⟨v,q⟩ := balance P b hz hm i
      have y : P.w * backOut P.dist b z m i ≤ frontOut P.dist b z i := by
        rw [q];apply le_add_of_nonneg_right;split <;> linarith
      have g := ih (allowed:=fun t => allowed (b::t)) ok v y
      have a : e i = frontOut P.dist b z i/P.w-backOut P.dist b z m i := by
        rw [q];unfold e;split <;> field_simp <;> ring
      rw [a];exact g
    have r := Errors.call (allowed:=allowed) (construction P.dist b hz hm) child
    rw [(sums P.dist b z m).1,(sums P.dist b z m).2,show z*P.dist.M b=p from div_mul_cancel₀ _ dm.ne',
      show ∑ i, e i = z/P.w-m by simp [e]] at r
    have a : p/(schedule (b::s)).w = z/P.w := by
      change p/(P.w*P.dist.M b) = (p/P.dist.M b)/P.w
      simp only [div_eq_mul_inv,mul_inv_rev];ring
    rw [a];exact r

def optimalError (allowed : List ℕ → Prop) := sInf {x : ℝ | Errors allowed 1 0 (2*x)}

theorem error_interval {n : ℕ} (budget : ∀ s, allowed s → valid n s) {s : List ℕ}
    (ok : allowed s) (best : ∀ t, allowed t → (schedule t).w ≤ (schedule s).w) :
    optimalError allowed ∈ Set.Icc ((1/(schedule s).w)/2^(n+4)) ((1/(schedule s).w)/2) := by
  have mem : (1/(schedule s).w)/2 ∈ {x : ℝ | Errors allowed 1 0 (2*x)} := by
    have e := guess_on_abstention (p:=1) (m:=0) s ok le_rfl (by simp)
    change Errors allowed 1 0 (2*((1/(schedule s).w)/2))
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    simpa using e
  have l : (1/(schedule s).w)/2^(n+4) ∈ lowerBounds {x : ℝ | Errors allowed 1 0 (2*x)} := by
    intro x hx
    obtain ⟨t,g,q⟩ := Errors.comparison (E:=2*x) hx budget
    have h := one_div_le_one_div_of_le (lt_of_lt_of_le zero_lt_one (schedule t).ge) (best _ g)
    exact (div_le_div_of_nonneg_right h (by positivity : (0:ℝ) ≤ 2^(n+4))).trans (by linarith only [q])
  exact ⟨le_csInf ⟨_,mem⟩ l,csInf_le ⟨_,l⟩ mem⟩

theorem uniform (s : List ℕ) (good : ∀ i ∈ s, 1 ≤ i) : optimalError (· = s) ∈
    Set.Icc ((1/(schedule s).w)/2^(s.sum+4)) ((1/(schedule s).w)/2) :=
  error_interval (s:=s) (by rintro _ rfl;exact ⟨rfl,good⟩) rfl (by rintro _ rfl;exact le_rfl)

end Quantum.Spin.Batch

end
