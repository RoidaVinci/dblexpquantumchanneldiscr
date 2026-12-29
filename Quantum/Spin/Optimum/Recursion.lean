import Quantum.Foundations.Common

/-! # Supporting lines and the optimal qubit policy -/

/-! ## Slopes -/

noncomputable section
open Real Set
namespace Quantum.Spin

/-- The squared weights of c on agreement and disagreement. -/
structure Optics where
  r : ℝ
  t : ℝ
  hr : 0 < r
  ht : 0 < t
  total : r + t = 1

def balanced : Optics := ⟨1/2,1/2,by norm_num,by norm_num,by norm_num⟩

variable (D : Optics)

/-- The tangent is `s*p - k*m`, with p and m the squared norms of
the half-sum and half-difference of the two unnormalized inputs. -/
inductive Line : ℕ → ℝ → ℝ → Prop
  | leaf {s : ℝ} (hs : s ∈ Ico (0:ℝ) 1) : Line 0 s (s/(1-s))
  | step {n : ℕ} {s a b k : ℝ} (left : Line n a k) (right : Line n s b)
      (eq : D.r*a = s+D.t*b) : Line (n+1) s k

structure Sheet (n : ℕ) where
  q : ℝ
  K : ℝ → ℝ
  pos : 0 < q
  zero : K 0 = 0
  cont : ContinuousOn K (Ico 0 q)
  inc : ∀ x y, 0 ≤ x → x ≤ y → y < q → y-x ≤ K y-K x
  full : ∀ w : ℝ, 0 ≤ w → ∃ s ∈ Ico (0:ℝ) q, K s = w
  cert : ∀ s ∈ Ico (0:ℝ) q, Line D n s (K s)

def leaf : Sheet D 0 where
  q := 1
  K s := s/(1-s)
  pos := one_pos
  zero := by norm_num
  cont := continuousOn_id.div (continuousOn_const.sub continuousOn_id)
    (fun x hx => (sub_pos.mpr hx.2).ne')
  inc x y hx hxy hy := by
    have u : 0 < 1-y := by linarith
    have v : 0 < 1-x := by linarith
    have a : (1-y)*(1-x) ≤ 1 := by nlinarith
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left a (sub_nonneg.mpr hxy)]
  full w hw := by
    have a : 0 < 1+w := by positivity
    refine ⟨w/(1+w), ⟨by positivity, (div_lt_iff₀ a).mpr (by linarith)⟩, ?_⟩
    rw [show 1-w/(1+w) = 1/(1+w) by field_simp; ring]
    field_simp
  cert _ h := .leaf h

namespace Sheet
variable {D} {n : ℕ} (F : Sheet D n)

lemma above {s : ℝ} (h : s ∈ Ico 0 F.q) : s ≤ F.K s := by
  simpa [F.zero] using F.inc 0 s le_rfl h.1 h.2

def advance (s : ℝ) := (s+D.t*F.K s)/D.r

lemma adv_zero : F.advance 0 = 0 := by simp [advance,F.zero]

lemma adv_eq (s : ℝ) : D.r * F.advance s = s+D.t*F.K s :=
  mul_div_cancel₀ _ D.hr.ne'

lemma adv_cont : ContinuousOn F.advance (Ico 0 F.q) :=
  (continuousOn_id.add (continuousOn_const.mul F.cont)).div_const _

lemma adv_inc {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y < F.q) :
    y-x ≤ F.advance y - F.advance x := by
  apply le_of_mul_le_mul_left _ D.hr
  have h := F.inc _ _ hx hxy hy
  rw [mul_sub D.r (F.advance y), F.adv_eq, F.adv_eq]
  have g := mul_nonneg D.ht.le (sub_nonneg.mpr hxy)
  nlinarith only [g,mul_le_mul_of_nonneg_left h D.ht.le,
    congrArg (fun a : ℝ => a*(y-x)) D.total]

lemma adv_strict : StrictMonoOn F.advance (Ico 0 F.q) := by
  intro x hx y hy h
  exact sub_pos.mp ((sub_pos.mpr h).trans_le (F.adv_inc hx.1 h.le hy.2))

lemma adv_all (v : ℝ) (hv : 0 ≤ v) : ∃ s ∈ Ico 0 F.q, F.advance s = v := by
  obtain ⟨b,hb,eb⟩ := F.full (D.r*v/D.t) (div_nonneg (mul_nonneg D.hr.le hv) D.ht.le)
  have hi : v ≤ F.advance b := by
    apply le_of_mul_le_mul_left _ D.hr
    rw [F.adv_eq,eb,mul_div_cancel₀ _ D.ht.ne']
    exact le_add_of_nonneg_left hb.1
  have sub : Icc 0 b ⊆ Ico 0 F.q := fun _ h => ⟨h.1,h.2.trans_lt hb.2⟩
  obtain ⟨s,hs,e⟩ := intermediate_value_Icc hb.1 (F.adv_cont.mono sub)
    (show v ∈ Icc (F.advance 0) (F.advance b) from ⟨by rwa [F.adv_zero],hi⟩)
  exact ⟨s,sub hs,e⟩

def root := (F.adv_all F.q F.pos.le).choose

lemma root_spec : F.root ∈ Ioo 0 F.q ∧ F.advance F.root = F.q := by
  obtain ⟨h,e⟩ := (F.adv_all F.q F.pos.le).choose_spec
  change F.root ∈ Ico 0 F.q at h
  change F.advance F.root = F.q at e
  refine ⟨⟨h.1.lt_of_ne ?_,h.2⟩,e⟩
  intro a
  rw [← a,F.adv_zero] at e
  exact F.pos.ne e

lemma root_in : F.root ∈ Ico 0 F.q := ⟨F.root_spec.1.1.le,F.root_spec.1.2⟩
lemma smaller : Ico 0 F.root ⊆ Ico 0 F.q := fun _ h => ⟨h.1,h.2.trans F.root_spec.1.2⟩
lemma adv_in {x : ℝ} (h : x ∈ Ico 0 F.root) : F.advance x ∈ Ico 0 F.q := by
  have k := F.adv_inc (x:=0) le_rfl h.1 (F.smaller h).2
  rw [F.adv_zero] at k
  exact ⟨by linarith [h.1],(F.adv_strict (F.smaller h) F.root_in h.2).trans_eq F.root_spec.2⟩

def next : Sheet D (n+1) where
  q := F.root
  K := F.K ∘ F.advance
  pos := F.root_spec.1.1
  zero := by simp [F.adv_zero,F.zero]
  cont := F.cont.comp (F.adv_cont.mono F.smaller) (fun _ h => F.adv_in h)
  inc x y hx hxy hy := by
    have a := F.adv_inc hx hxy (F.smaller ⟨hx.trans hxy,hy⟩).2
    exact a.trans (F.inc _ _ (F.adv_in ⟨hx,hxy.trans_lt hy⟩).1
      (sub_nonneg.mp ((sub_nonneg.mpr hxy).trans a)) (F.adv_in ⟨hx.trans hxy,hy⟩).2)
  full w hw := by
    obtain ⟨v,hv,ev⟩ := F.full w hw
    obtain ⟨s,hs,es⟩ := F.adv_all v hv.1
    refine ⟨s,⟨hs.1,?_⟩,by simpa only [Function.comp_apply,es] using ev⟩
    apply (F.adv_strict.lt_iff_lt hs F.root_in).mp
    rw [es,F.root_spec.2]
    exact hv.2
  cert s hs := .step (F.cert _ (F.adv_in hs)) (F.cert _ (F.smaller hs)) (F.adv_eq _)

end Sheet

def sheet : (n : ℕ) → Sheet D n
  | 0 => leaf D
  | n+1 => (sheet n).next

end Quantum.Spin

end

/-! ## Policy -/

noncomputable section
open Real Set
namespace Quantum.Spin

variable (D : Optics)

/-- Squared amplitudes (p,m) of the real qubit (√p, ±√m).
The leaf reads X. A step divides p between c and b, keeping m on a. -/
inductive Play : ℕ → ℝ → ℝ → ℝ → Prop
  | read {p m : ℝ} (hp : 0 ≤ p) (hm : 0 ≤ m) : Play 0 p m ((√p-√m)^2)
  | step {n : ℕ} {p m c b x y : ℝ} (hc : 0 ≤ c) (hb : 0 ≤ b) (hm : 0 ≤ m)
      (sum : c+b=p) (left : Play n (D.r*c) m x) (right : Play n b (D.t*c) y) :
      Play (n+1) p m (x+y)

variable {D} {n : ℕ} {p m e s k : ℝ}

theorem Play.scale (h : Play D n p m e) {z : ℝ} (hz : 0 ≤ z) :
    Play D n (z*p) (z*m) (z*e) := by
  induction h with
  | @read p m hp hm =>
    convert Play.read (D:=D) (mul_nonneg hz hp) (mul_nonneg hz hm) using 1
    rw [Real.sqrt_mul hz,Real.sqrt_mul hz,← mul_sub,mul_pow,Real.sq_sqrt hz]
  | @step n p m c b x y hc hb hm eq _ _ ih jh =>
    rw [mul_add z x y]
    exact .step (mul_nonneg hz hc) (mul_nonneg hz hb) (mul_nonneg hz hm)
      (by rw [← mul_add,eq]) (by rwa [mul_left_comm]) (by rwa [mul_left_comm])

lemma Line.nonneg (h : Line D n s k) : 0 ≤ s ∧ s ≤ k := by
  induction h with
  | @leaf s hs =>
    exact ⟨hs.1,(le_div_iff₀ (sub_pos.mpr hs.2)).mpr (by nlinarith [sq_nonneg s])⟩
  | @step n s a b k _ _ eq ih jh =>
    refine ⟨jh.1,le_trans ?_ ih.2⟩
    apply le_of_mul_le_mul_left _ D.hr
    have h := mul_nonneg D.ht.le (jh.1.trans jh.2)
    nlinarith only [eq,h,mul_nonneg D.ht.le jh.1,congrArg (fun u => u*s) D.total]

/-- Every supporting line has an explicit contact policy. Its ratio m/p is
strictly positive, so the B continuation can be scaled to any desired c. -/
theorem Line.contact (h : Line D n s k) : ∃ u : ℝ, 0 < u ∧ Play D n 1 u (s-k*u) := by
  induction h with
  | @leaf s hs =>
    have hs' := sub_pos.mpr hs.2
    refine ⟨(1-s)^2,by positivity,?_⟩
    convert Play.read (D:=D) zero_le_one (sq_nonneg (1-s)) using 1
    rw [Real.sqrt_one,Real.sqrt_sq hs'.le]
    field_simp
    ring
  | @step n s a b k _ _ eq ih jh =>
    obtain ⟨u,hu,A⟩ := ih
    obtain ⟨v,hv,B⟩ := jh
    have ht := D.ht
    have hr := D.hr
    let c := v/(v+D.t)
    let w := D.t/(v+D.t)
    have hc : 0 < c := by unfold c; positivity
    have hw : 0 < w := by unfold w; positivity
    have cw : c+w = 1 := by unfold c w; field_simp
    have wv : w*v = D.t*c := by unfold c w; ring
    have X := A.scale (mul_pos hr hc).le
    have Y := B.scale hw.le
    rw [mul_one] at X
    rw [mul_one,wv] at Y
    refine ⟨_,mul_pos (mul_pos hr hc) hu,?_⟩
    convert Play.step hc.le hw.le (mul_pos (mul_pos hr hc) hu).le cw X Y using 1
    linear_combination -c*eq - s*cw + b*wv

/-- Exact endpoint policy, with a common input, for every finite budget. -/
theorem optimalPolicy (D : Optics) (n : ℕ) : Play D n 1 0 (sheet D n).q := by
  induction n with
  | zero => simpa [sheet,leaf] using (Play.read (D:=D) zero_le_one (le_refl (0:ℝ)))
  | succ n ih =>
    let F := sheet D n
    change Play D n 1 0 F.q at ih
    change Play D (n+1) 1 0 F.root
    obtain ⟨v,hv,B⟩ := (F.cert _ F.root_in).contact
    have ht := D.ht
    have hr := D.hr
    let c := v/(v+D.t)
    let w := D.t/(v+D.t)
    have hc : 0 < c := by unfold c; positivity
    have hw : 0 < w := by unfold w; positivity
    have cw : c+w = 1 := by unfold c w; field_simp
    have wv : w*v = D.t*c := by unfold c w; ring
    have X := ih.scale (mul_pos hr hc).le
    have Y := B.scale hw.le
    rw [mul_one,mul_zero] at X
    rw [mul_one,wv] at Y
    have eq := F.adv_eq F.root
    rw [F.root_spec.2] at eq
    convert Play.step hc.le hw.le le_rfl cw X Y using 1
    linear_combination -c*eq - F.root*cw + F.K F.root*wv

end Quantum.Spin

end
