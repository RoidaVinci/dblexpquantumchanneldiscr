import Quantum.Spin.Batches.Moments

/-! # The backward step for an adaptive batch schedule -/

/-! ## Batch Step -/

noncomputable section
open Real Set Finset
namespace Quantum.Spin.Batch

variable {I J : Type} [Fintype I] [Fintype J]

/-- Generating polynomials of the two tensor rows, evaluated at `3+2n`.
`c,a` count the two nontrivial columns. The exponent `k` counts agreements.
Input and output signs use squared half-sum and half-difference norms. -/
structure Block (b : ℕ) (c a : I → ℕ) (k : J → ℕ) (x y : I → ℝ) (p m : J → ℝ) : Prop where
  cols : ∀ i, c i + a i ≤ b
  rows : ∀ j, k j ≤ b
  xpos : ∀ i, 0 ≤ x i
  ypos : ∀ i, 0 ≤ y i
  signed : ∀ n, (∑ j, t n ^ k j * (p j-m j)) = ∑ i, val (c i) (a i) n * (x i-y i)
  mass : ∀ n, (∑ j, t n ^ k j * (p j+m j)) = ∑ i, total (c i) (a i) n * (x i+y i)

lemma exchange (D : Law) (v : I → ℕ → ℝ) (f : I → ℝ) (b : ℕ)
    (hv : ∀ i n, v i n ∈ Icc 0 (t n^b)) :
    D.E (fun n => ∑ i, v i n * f i) = ∑ i, D.E (v i)*f i := by
  have h (i : I) : Summable (fun n => v i n * f i * D.r ^ n) := by
    simp_rw [mul_right_comm (v i _) (f i)]
    exact (D.series b (hv i)).mul_right (f i)
  simp only [Law.E,Finset.sum_mul]
  rw [Summable.tsum_finsetSum (fun i _ => h i),mul_sum]
  apply sum_congr rfl
  intro i _
  simp_rw [mul_right_comm (v i _) (f i)]
  rw [tsum_mul_right];ring

variable {b : ℕ} {c a : I → ℕ} {k : J → ℕ} {x y : I → ℝ} {p m : J → ℝ}

theorem Block.support (h : Block b c a k x y p m) (D : Law) :
    (∑ i, x i) - D.W*D.M b*(∑ i, y i) ≤ ∑ j, D.M (k j)*(p j-D.W*m j) := by
  have u := eval_sum D k (fun j => p j-m j)
  have v := eval_sum D k (fun j => p j+m j)
  simp_rw [h.signed] at u
  simp_rw [h.mass] at v
  rw [exchange D (fun i => val (c i) (a i)) (fun i => x i-y i) b (fun i n =>
    ⟨(ranges (h.cols i) n).1,(ranges (h.cols i) n).2.1.trans (ranges (h.cols i) n).2.2⟩)] at u
  rw [exchange D (fun i => total (c i) (a i)) (fun i => x i+y i) b (fun i n =>
    ⟨(ranges (h.cols i) n).1.trans (ranges (h.cols i) n).2.1,(ranges (h.cols i) n).2.2⟩)] at v
  have e : (∑ j, D.M (k j)*(p j-D.W*m j)) = (D.W+1)/2*(∑ j, D.M (k j)*(p j-m j)) -
      (D.W-1)/2*(∑ j, D.M (k j)*(p j+m j)) := by
    rw [mul_sum,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  rw [e,u,v,mul_sum,mul_sum,mul_sum,← sum_sub_distrib,← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  linarith only [mul_le_mul_of_nonneg_right (word_lower D (c i) (a i)) (h.xpos i),
    mul_le_mul_of_nonneg_right (word_upper D (h.cols i)) (h.ypos i)]

lemma Law.m_mono (D : Law) {k b : ℕ} (h : k ≤ b) : D.M k ≤ D.M b := by
  apply D.mono b (fun n => by positivity) _ (fun _ => le_rfl)
  intro n
  exact pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α:=ℝ) n]) h

theorem Block.propagate (h : Block b c a k x y p m) (P : Price) (e : J → ℝ)
    (pos : ∀ j, 0 ≤ e j) (child : ∀ j, p j-P.w*m j ≤ P.w*e j) :
    (∑ i, x i) - (P.add b).w*(∑ i, y i) ≤ (P.add b).w*∑ j, e j := by
  have d := h.support P.dist
  rw [P.weight] at d
  apply d.trans
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  have a : 0 ≤ P.dist.M (k j) := (show 0 ≤ (3:ℝ)^(k j) by positivity).trans (P.dist.m_lower _)
  have z : 0 ≤ P.w := by linarith [P.ge]
  apply (mul_le_mul_of_nonneg_left (child j) a).trans
  exact (mul_le_mul_of_nonneg_right (P.dist.m_mono (h.rows j)) (mul_nonneg z (pos j))).trans_eq
    (by simp only [Price.add];ring)

end Quantum.Spin.Batch

end

/-! ## Batch Tree -/

noncomputable section
open Real Set Finset
namespace Quantum.Spin.Batch

def back (P : Price) : List ℕ → Price
  | [] => P
  | b::s => (back P s).add b

lemma back_base (s : List ℕ) : back base s = schedule s := by
  induction s with
  | nil => rfl
  | cons b s ih => rw [back,schedule,ih]

/-- `allowed` contains the remaining schedules. An instrument may choose a
different schedule on each outcome. The last two state coordinates are
squared half-amplitudes. The last argument is the nonnegative cost. -/
inductive Test (P : Price) : (List ℕ → Prop) → ℝ → ℝ → ℝ → Prop
  | stop {allowed : List ℕ → Prop} {p m e : ℝ} (ok : allowed []) (hm : 0 ≤ m)
      (he : 0 ≤ e) (price : p-P.w*m ≤ P.w*e) : Test P allowed p m e
  | sum {allowed : List ℕ → Prop} {p m e p' m' e' : ℝ}
      (left : Test P allowed p m e) (right : Test P allowed p' m' e') :
      Test P allowed (p+p') (m+m') (e+e')
  | call {allowed : List ℕ → Prop} {I J : Type} [Fintype I] [Fintype J] [Nonempty J]
      {b : ℕ} {c a : I → ℕ} {k : J → ℕ} {x y : I → ℝ} {p m e : J → ℝ}
      (h : Block b c a k x y p m) (child : ∀ j, Test P (fun s => allowed (b::s)) (p j) (m j) (e j)) :
      Test P allowed (∑ i, x i) (∑ i, y i) (∑ j, e j)

lemma weaker {p m e x y : ℝ} (hm : 0 ≤ m) (he : 0 ≤ e) (h : p-x*m ≤ x*e) (le : x ≤ y) :
    p-y*m ≤ y*e := by linarith only [h,mul_le_mul_of_nonneg_right le hm,mul_le_mul_of_nonneg_right le he]

/-- A single deterministic schedule supplies the common supporting line,
even when the actual choice at every node depends on all earlier outcomes. -/
theorem Test.fixed {allowed : List ℕ → Prop} {P : Price} {p m e : ℝ} (h : Test P allowed p m e) :
    0 ≤ m ∧ 0 ≤ e ∧ ∃ s, allowed s ∧ p - (back P s).w*m ≤ (back P s).w*e := by
  classical
  induction h with
  | stop ok hm he price => exact ⟨hm,he,[],ok,price⟩
  | sum _ _ h g =>
    obtain ⟨a,b,s,k,q⟩ := h
    obtain ⟨c,d,t,l,r⟩ := g
    refine ⟨add_nonneg a c,add_nonneg b d,?_⟩
    rcases le_total (back P s).w (back P t).w with u|u
    · exact ⟨t,l,by linarith only [r,weaker a b q u]⟩
    · exact ⟨s,k,by linarith only [q,weaker c d r u]⟩
  | @call allowed I J _ _ _ b c a k x y p m e h _ ih =>
    choose s hs rs using fun j => (ih j).2.2
    obtain ⟨j,_,le⟩ := exists_max_image (univ : Finset J) (fun j => (back P (s j)).w) univ_nonempty
    refine ⟨sum_nonneg (fun i _ => h.ypos i),sum_nonneg (fun i _ => (ih i).2.1), b::s j,hs j,?_⟩
    exact h.propagate (back P (s j)) e (fun i => (ih i).2.1) (fun i =>
      weaker (ih i).1 (ih i).2.1 (rs i) (le i (mem_univ i)))

theorem Test.abstention {allowed : List ℕ → Prop} {e : ℝ} (h : Test base allowed 1 0 e) :
    ∃ s, allowed s ∧ 1/(schedule s).w ≤ e := by
  obtain ⟨_,_,s,a,b⟩ := h.fixed
  rw [back_base,mul_zero,sub_zero,mul_comm] at b
  exact ⟨s,a,(div_le_iff₀ (lt_of_lt_of_le zero_lt_one (schedule s).ge)).mpr b⟩

theorem fixed_schedule {s : List ℕ} {e : ℝ} (h : Test base (· = s) 1 0 e) :
    1/(schedule s).w ≤ e := by
  obtain ⟨_,rfl,q⟩ := h.abstention
  exact q

theorem serial_bound {n : ℕ} {e : ℝ} (h : Test base (· = List.replicate n 1) 1 0 e) : Z n ≤ e := by
  rw [← abstention_schedule];exact fixed_schedule h

theorem parallel_bound {n : ℕ} {e : ℝ} (h : Test base (· = [n]) 1 0 e) : 1/(3:ℝ)^n ≤ e := by
  rw [← parallel];exact fixed_schedule h

end Quantum.Spin.Batch

end
