import Quantum.Spin.Optimum.Rate
import Mathlib.Analysis.SpecificLimits.Normed

/-! # A moment bound and its dual certificate -/

/-! ## Moments -/

noncomputable section
open Real Set Finset Filter
namespace Quantum.Spin.Batch

structure Law where
  r : ℝ
  lo : 0 ≤ r
  hi : r < 1

def law (w : ℝ) (hw : 1 ≤ w) : Law :=
  ⟨(w-1)/(w+1),div_nonneg (by linarith) (by linarith),
    (div_lt_one (by linarith : 0 < w+1)).mpr (by linarith)⟩

namespace Law
variable (D : Law)

def W := (1+D.r)/(1-D.r)
def E (f : ℕ → ℝ) := (1-D.r)*∑' n, f n * D.r^n
def M (k : ℕ) := D.E fun n => (3+2*(n:ℝ))^k

lemma wlaw (w : ℝ) (hw : 1 ≤ w) : (law w hw).W = w := by
  rw [W,div_eq_iff (sub_pos.mpr (law w hw).hi).ne']
  simp only [law]
  have a : 0 < w+1 := by linarith
  field_simp
  ring

lemma wge : 1 ≤ D.W := by
  rw [W,le_div_iff₀ (sub_pos.mpr D.hi)]
  linarith [D.lo]

lemma norm_lt : ‖D.r‖ < 1 := by rw [Real.norm_of_nonneg D.lo]; exact D.hi

lemma series {f : ℕ → ℝ} (k : ℕ) (h : ∀ n : ℕ, f n ∈ Icc (0:ℝ) ((3+2*(n:ℝ))^k)) :
    Summable (fun n => f n * D.r^n) := by
  have p := (summable_geometric_of_norm_lt_one D.norm_lt).add
    (summable_pow_mul_geometric_of_norm_lt_one k D.norm_lt)
  apply Summable.of_nonneg_of_le (fun n => mul_nonneg (h n).1 (pow_nonneg D.lo _)) _
    (p.mul_left ((5:ℝ)^k))
  intro n
  change f n * D.r^n ≤ 5^k * (D.r^n + n^k * D.r^n)
  have e : (3+2*(n:ℝ))^k ≤ 5^k*(1+(n:ℝ)^k) := by
    by_cases z : n = 0
    · subst n
      refine (pow_le_pow_left₀ (by positivity) (show 3+2*((0:ℕ):ℝ) ≤ 5 by norm_num) k).trans ?_
      exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))
    have hn : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr z
    have a := pow_le_pow_left₀ (by positivity) (show 3+2*(n:ℝ) ≤ 5*n by linarith) k
    rw [mul_pow] at a
    linarith [show 0 ≤ (5:ℝ)^k by positivity]
  exact (mul_le_mul_of_nonneg_right ((h n).2.trans e) (pow_nonneg D.lo n)).trans_eq (by ring)

lemma mono {f g : ℕ → ℝ} (k : ℕ) (hf : ∀ n, 0 ≤ f n) (h : ∀ n, f n ≤ g n)
    (hg : ∀ n : ℕ, g n ≤ (3+2*(n:ℝ))^k) : D.E f ≤ D.E g := by
  apply mul_le_mul_of_nonneg_left _ (sub_pos.mpr D.hi).le
  exact Summable.tsum_le_tsum (fun n => mul_le_mul_of_nonneg_right (h n) (pow_nonneg D.lo _))
    (D.series k fun n => ⟨hf n,(h n).trans (hg n)⟩)
    (D.series k fun n => ⟨(hf n).trans (h n),hg n⟩)

lemma shift {f : ℕ → ℝ} (k : ℕ) (h : ∀ n : ℕ, f n ∈ Icc (0:ℝ) ((3+2*(n:ℝ))^k)) :
    D.E f = (1-D.r)*f 0 + D.r*D.E (fun n => f (n+1)) := by
  unfold E
  rw [(D.series k h).tsum_eq_zero_add]
  simp only [pow_zero,mul_one,pow_succ,← mul_assoc,tsum_mul_right]
  ring

lemma const (x : ℝ) : D.E (fun _ => x) = x := by
  rw [E,tsum_mul_left,tsum_geometric_of_lt_one D.lo D.hi]
  have h := sub_pos.mpr D.hi
  field_simp

lemma m0 : D.M 0 = 1 := by simp [M,D.const]

lemma m_lower (k : ℕ) : 3^k ≤ D.M k := by
  rw [← D.const (3^k)]
  exact D.mono k (fun _ => by positivity) (fun _ => pow_le_pow_left₀ (by norm_num)
    (le_add_of_nonneg_right (by positivity)) _) (fun _ => le_rfl)

lemma m_one : D.M 1 = D.W+2 := by
  let f := fun n : ℕ => 3+2*(n:ℝ)
  have h : ∀ n : ℕ, f n ∈ Icc (0:ℝ) ((3+2*(n:ℝ))^1) := fun n => ⟨by unfold f; positivity,by simp [f]⟩
  have e : D.E (fun n => f (n+1)) = D.E f + 2 := by
    have z := (summable_geometric_of_norm_lt_one D.norm_lt).mul_left 2
    have u : (fun n => f (n+1)*D.r^n) = (fun n => f n*D.r^n + 2*D.r^n) := by
      funext n; unfold f;push_cast;ring
    conv => rhs; rhs; rw [← D.const 2]
    rw [E,E,E,u,(D.series 1 h).tsum_add z,mul_add]
  have a := D.shift 1 h
  rw [e,show f 0 = 3 by norm_num [f]] at a
  have b : D.M 1 = D.E f := by simp [M,f]
  rw [b,W,← sub_eq_iff_eq_add,eq_div_iff (sub_pos.mpr D.hi).ne']
  linarith

lemma parallel (n : ℕ) : (law 1 le_rfl).M n = 3^n := by
  let f := fun j : ℕ => (3+2*(j:ℝ))^n
  have a := (law 1 le_rfl).shift (f:=f) n (fun _ => ⟨by unfold f; positivity,le_rfl⟩)
  simpa [M,law,f] using a

end Law

structure Price where
  w : ℝ
  ge : 1 ≤ w

def Price.dist (P : Price) := law P.w P.ge
lemma Price.weight (P : Price) : P.dist.W = P.w := Law.wlaw _ _
def Price.add (P : Price) (k : ℕ) : Price :=
  ⟨P.w * P.dist.M k, one_le_mul_of_one_le_of_one_le P.ge
    ((one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3)).trans (P.dist.m_lower k))⟩

def base : Price := ⟨1,le_rfl⟩
def schedule : List ℕ → Price
  | [] => base
  | b::s => (schedule s).add b

theorem parallel (n : ℕ) : (schedule [n]).w = 3^n := by
  change 1 * (law 1 le_rfl).M n = _
  rw [one_mul,Law.parallel]

theorem single_step (P : Price) : (P.add 1).w = (1+P.w)^2-1 := by
  simp only [Price.add,Law.m_one,P.weight];ring

theorem single_calls (n : ℕ) : (schedule (List.replicate n 1)).w = (2:ℝ)^(2^n:ℕ)-1 := by
  induction n with
  | zero => norm_num [schedule,base]
  | succ n ih => rw [List.replicate_succ,schedule,single_step,ih,pow_succ 2 n,pow_mul];ring

theorem abstention_schedule (n : ℕ) : 1/(schedule (List.replicate n 1)).w = Z n := by
  rw [single_calls];rfl

end Quantum.Spin.Batch

end

/-! ## Batch Dual -/

noncomputable section
open Real Set Finset
namespace Quantum.Spin.Batch

def t (n : ℕ) : ℝ := 3+2*n
def val (c a n : ℕ) := (1+(n:ℝ))^c * (t n)^a
def total (c a n : ℕ) := (2+(n:ℝ))^c * (t n)^a

lemma ranges {c a b : ℕ} (h : c+a ≤ b) (n : ℕ) :
    0 ≤ val c a n ∧ val c a n ≤ total c a n ∧ total c a n ≤ t n ^ b := by
  have ht : 1 ≤ t n := by unfold t; linarith [Nat.cast_nonneg (α:=ℝ) n]
  have u : 0 ≤ t n := by linarith
  refine ⟨by unfold val; positivity, mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity),?_⟩
  apply le_trans _ (pow_le_pow_right₀ ht h)
  rw [pow_add];unfold total
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (by unfold t;linarith [Nat.cast_nonneg (α:=ℝ) n]) _) (by positivity)

theorem word_lower (D : Law) (c a : ℕ) :
    1 ≤ (D.W+1)/2 * D.E (val c a) - (D.W-1)/2 * D.E (total c a) := by
  have ha (n : ℕ) : total c a n ≤ val c a (n+1) := by
    unfold val total t
    push_cast
    rw [show (1:ℝ)+(n+1)=2+n by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)
  have l : Summable (fun n => total c a n*D.r^n) := D.series (c+a) (fun n =>
    ⟨le_trans (ranges (le_refl (c+a)) n).1 (ranges (le_refl (c+a)) n).2.1,
      (ranges (le_refl (c+a)) n).2.2⟩)
  have u := D.series (f:=val c a) (c+a) (fun n => ⟨(ranges (le_refl (c+a)) n).1,
    (ranges (le_refl (c+a)) n).2.1.trans (ranges (le_refl (c+a)) n).2.2⟩)
  have s : D.r * D.E (total c a) ≤ D.E (val c a) - (1-D.r)*val c a 0 := by
    unfold Law.E
    rw [u.tsum_eq_zero_add,pow_zero,mul_one,mul_add,add_sub_cancel_left,mul_left_comm,
        ← tsum_mul_left]
    apply mul_le_mul_of_nonneg_left _ (sub_pos.mpr D.hi).le
    apply Summable.tsum_le_tsum _ (l.mul_left _) ((summable_nat_add_iff 1).mpr u)
    intro n
    apply le_trans _ (mul_le_mul_of_nonneg_right (ha n) (pow_nonneg D.lo (n+1)))
    rw [pow_succ];exact le_of_eq (by ring)
  have v : 1 ≤ val c a 0 := by simp [val,t,one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3)]
  have p := sub_pos.mpr D.hi
  rw [Law.W]
  field_simp
  nlinarith only [s,mul_le_mul_of_nonneg_left v p.le]

theorem word_upper (D : Law) {c a b : ℕ} (h : c+a ≤ b) :
    (D.W+1)/2 * D.E (val c a) + (D.W-1)/2 * D.E (total c a) ≤ D.W*D.M b := by
  have hv : D.E (val c a) ≤ D.M b := D.mono b (fun n => (ranges h n).1)
    (fun n => (ranges h n).2.1.trans (ranges h n).2.2) (fun _ => le_rfl)
  have hu : D.E (total c a) ≤ D.M b := D.mono b (fun n => (ranges h n).1.trans (ranges h n).2.1)
    (fun n => (ranges h n).2.2) (fun _ => le_rfl)
  linarith only [mul_le_mul_of_nonneg_left hv (show 0 ≤ D.W+1 by linarith [D.wge]),
    mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr D.wge)]

lemma eval_sum (D : Law) {J : Type} [Fintype J] (k : J → ℕ) (f : J → ℝ) :
    (∑ j, D.M (k j) * f j) = D.E (fun n => ∑ j, (t n)^(k j)*f j) := by
  have a (j : J) : Summable (fun n => t n ^ k j * f j * D.r ^ n) := by
    have h := (D.series (f:=fun n => t n ^ k j) (k j) (fun n => ⟨by unfold t;positivity,le_rfl⟩)).mul_right (f j)
    simp_rw [mul_right_comm (t _ ^ k j) (f j)]
    exact h
  simp only [Law.M,Law.E,Finset.sum_mul]
  rw [Summable.tsum_finsetSum (fun j _ => a j),mul_sum]
  apply sum_congr rfl
  intro j _
  simp_rw [mul_right_comm (t _ ^ k j) (f j)]
  rw [tsum_mul_right];unfold t;ring

end Quantum.Spin.Batch

end
