import Quantum.Spin.Records.TraceDistance
import Quantum.Spin.Records.LastSign

/-! # Four detector records and the joint history -/

/-! ## Raw -/

noncomputable section
open Real Finset Set
namespace Quantum.Spin
variable {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] {D : Optics} {n : ℕ}

/-- A separate continuation for each of the four detector records. -/
inductive Raw (D : Optics) : (H : Type) → [NormedAddCommGroup H] →
    [InnerProductSpace ℂ H] → ℕ → Type 1 where
  | read {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [NormedAddCommGroup G] [InnerProductSpace ℂ G] (M : H →ₗᵢ[ℂ] Double G) : Raw D H 0
  | call {n : ℕ} {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [NormedAddCommGroup G] [InnerProductSpace ℂ G] (T : Prep H G)
      (F : Bool → Bool → Raw D G n) : Raw D H (n+1)

namespace Raw

def wrong (p : Bool) : {H : Type} → [NormedAddCommGroup H] → [InnerProductSpace ℂ H] →
    {n : ℕ} → Raw D H n → H → ℝ
  | _,_,_,_,@Raw.read _ _ _ _ _ _ _ M,x => Circuit.fail M p x
  | _,_,_,_,@Raw.call _ _ _ _ _ _ _ _ T F,x => ∑ l, ∑ j, wrong p (F l j) (row D T p l j x)

def error (C : Raw D H n) (x y : H) := C.wrong true (x+y) + C.wrong false (x-y)

lemma row_smul (D : Optics) (T : Prep H G) (p l j : Bool) (z : ℂ) (x : H) :
    row D T p l j (z • x) = z • row D T p l j x := by
  cases p <;> cases l <;> cases j <;> simp [row,sgn,amp,smul_add,smul_comm _ z]

lemma scale (C : Raw D H n) (p : Bool) (z : ℂ) (x : H) : C.wrong p (z • x) = ‖z‖^2*C.wrong p x := by
  induction C with
  | read M => cases p <;> simp [wrong,Circuit.fail,norm_smul,mul_pow]
  | call T F ih => simp only [wrong,row_smul,ih,mul_sum]

lemma signed (C : Raw D H n) (p j : Bool) (x : H) : C.wrong p (sgn j x) = C.wrong p x := by
  cases j
  · simpa only [sgn,Bool.false_eq_true,if_false,neg_one_smul,norm_neg,norm_one,one_pow,one_mul]
      using C.scale p (-1) x
  · rfl

def part (D : Optics) (T : Prep H G) (l j : Bool) (x y : H) :=
  if l then amp (1/2) (amp D.r (T.c x) + sgn j (T.a x))
  else amp (1/2) (T.b x + sgn j (amp D.t (T.c y)))

lemma halves (D : Optics) (T : Prep H G) (l j : Bool) (x y : H) :
    row D T true l j (x+y) = (if l then id else sgn j) (part D T l j x y + part D T l j y x) ∧
    row D T false l j (x-y) = (if l then id else sgn (!j)) (part D T l j x y - part D T l j y x) := by
  cases l <;> cases j <;>
    simp only [row,part,sgn,Bool.not_true,Bool.not_false,if_true,Bool.false_eq_true,if_false,
      id_eq,map_add,map_sub,amp,smul_add,smul_sub,smul_neg] <;> constructor <;> abel

lemma error_step (T : Prep H G) (F : Bool → Bool → Raw D G n) (x y : H) :
    (call T F).error x y = ∑ l, ∑ j, (F l j).error (part D T l j x y) (part D T l j y x) := by
  rw [error,wrong,wrong,← sum_add_distrib]
  apply sum_congr rfl;intro l _;rw [← sum_add_distrib]
  apply sum_congr rfl;intro j _
  rw [(halves D T l j x y).1,(halves D T l j x y).2]
  cases l <;> simp only [Bool.false_eq_true,if_false,if_true,id_eq,signed,error]

lemma part_a (D : Optics) (T : Prep H G) (x y : H) : (∑ j, ‖part D T true j x y‖^2) =
    D.r*‖T.c x‖^2+‖T.a x‖^2 := by simp only [part,if_true,sign_mass,amp_sq D.hr.le]
lemma part_b (D : Optics) (T : Prep H G) (x y : H) : (∑ j, ‖part D T false j x y‖^2) =
    ‖T.b x‖^2+D.t*‖T.c y‖^2 := by simp only [part,Bool.false_eq_true,if_false,sign_mass,amp_sq D.ht.le]

def defect : {H : Type} → [NormedAddCommGroup H] → [InnerProductSpace ℂ H] →
    {n : ℕ} → Raw D H n → H → H → ℕ → ℝ
  | _,_,_,_,@Raw.read _ _ _ _ _ _ _ _,_,_,_ => 0
  | _,_,_,_,@Raw.call _ _ _ _ _ _ _ _ T _,x,y,0 => T.loss x y
  | _,_,_,_,@Raw.call _ _ _ _ _ _ _ _ T F,x,y,i+1 =>
    ∑ l, ∑ j, defect (F l j) (part D T l j x y) (part D T l j y x) i

lemma pos (C : Raw D H n) (x y : H) (i : ℕ) : 0 ≤ C.defect x y i := by
  induction C generalizing i with
  | read => exact le_rfl
  | call T F ih =>
    cases i with
    | zero => simp only [defect,Prep.loss];positivity
    | succ i => exact sum_nonneg (fun l _ => sum_nonneg fun j _ => ih l j _ _ i)

lemma combine {p m e a : Bool → ℝ} (h : ∀ j, Run D n (p j) (m j) (e j) (a j)) :
    Run D n (∑ j, p j) (∑ j, m j) (∑ j, e j) (∑ j, a j) := by
  simp only [Fintype.sum_bool];exact .add (h true) (h false)

theorem gram (C : Raw D H n) (x y : H) :
    Run D n (‖x‖^2) (‖y‖^2) (C.error x y) (∑ i ∈ range n, C.defect x y i) := by
  induction C with
  | read M => rw [sum_range_zero];exact .leaf (sq_nonneg _) (sq_nonneg _) (read_lower M x y)
  | @call n H G _ _ _ _ T F ih =>
    have u (l : Bool) := combine fun j => ih l j (part D T l j x y) (part D T l j y x)
    have a := u true
    have b := u false
    rw [part_a,part_a] at a
    rw [part_b,part_b] at b
    have h := Run.step (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) a b
    rw [T.mass x,T.mass y] at h
    rw [error_step,Fintype.sum_bool,sum_range_succ']
    simp only [defect,Prep.loss,Fintype.sum_bool,sum_add_distrib] at h ⊢
    convert h using 1;ring

end Raw
end Quantum.Spin

end

/-! ## Raw Optimal -/

noncomputable section
open Real Finset Set
namespace Quantum.Spin.Raw
variable {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] {D : Optics} {n : ℕ}

theorem penalty (C : Raw D H n) (x : H) (hx : ‖x‖=1) :
    Circuit.optimum D n * (1+2*D.t/D.r*(∑ i ∈ range n, C.defect x 0 i)) ≤ C.error x 0 / 2 := by
  have h := C.gram x 0
  rw [hx,one_pow,norm_zero,zero_pow (by decide : 2 ≠ 0)] at h
  unfold Circuit.optimum;linarith only [h.penalty]

theorem lower (C : Raw D H n) (x : H) (hx : ‖x‖=1) : Circuit.optimum D n ≤ C.error x 0 / 2 := by
  have a : 0 ≤ ∑ i ∈ range n, C.defect x 0 i := sum_nonneg fun i _ => C.pos _ _ i
  have r := D.hr
  have t := D.ht
  exact (le_mul_of_one_le_right (half_pos (sheet D n).pos).le
    (le_add_of_nonneg_right (show 0 ≤ 2*D.t/D.r*(∑ i ∈ range n, C.defect x 0 i) by positivity))).trans (C.penalty x hx)

theorem optimal_zero (C : Raw D H n) (x : H) (hx : ‖x‖=1)
    (he : C.error x 0 / 2 = Circuit.optimum D n) {i : ℕ} (hi : i < n) : C.defect x 0 i = 0 := by
  have h := C.penalty x hx
  rw [he] at h
  have ht := D.ht
  have hr := D.hr
  have hq : 0 < Circuit.optimum D n := half_pos (sheet D n).pos
  have h1 := le_of_mul_le_mul_left (h.trans_eq (mul_one _).symm) hq
  have h2 := nonpos_of_mul_nonpos_right (by linarith only [h1] :
    2*D.t/D.r*(∑ i ∈ range n, C.defect x 0 i) ≤ 0) (by positivity : 0 < 2*D.t/D.r)
  exact le_antisymm ((single_le_sum (f:=C.defect x 0) (fun i _ => C.pos _ _ i)
    (mem_range.mpr hi)).trans h2) (C.pos _ _ _)

def prepare (U : G →ₗᵢ[ℂ] H) {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (T : Prep H K) : Prep G K where
  c := T.c.comp U.toLinearMap
  b := T.b.comp U.toLinearMap
  a := T.a.comp U.toLinearMap
  mass x := (T.mass (U x)).trans (by rw [U.norm_map])

def pre (U : G →ₗᵢ[ℂ] H) (C : Raw D H n) : Raw D G n := by
  cases C with
  | read M => exact .read (M.comp U)
  | call T F => exact .call (prepare U T) F

lemma pre_wrong (U : G →ₗᵢ[ℂ] H) (C : Raw D H n) (p : Bool) (x : G) :
    (pre U C).wrong p x = C.wrong p (U x) := by cases C <;> rfl

def compile : {H : Type} → [NormedAddCommGroup H] → [InnerProductSpace ℂ H] →
    {n : ℕ} → Circuit D H n → Raw D H n
  | _,_,_,_,@Circuit.read _ _ _ _ _ _ _ M => .read M
  | _,_,_,_,@Circuit.call _ _ _ _ _ _ _ _ T L R =>
    .call (tagProbe T) (fun l j => pre (Circuit.undo l j) (if l then compile L else compile R))

lemma decode (T : Prep H G) (C : Raw D (Double G) n) (p l j : Bool) (x : H) :
    (pre (Circuit.undo l j) C).wrong p (row D (tagProbe T) p l j x) =
    (1/2)*C.wrong p (letter D T p l x) := by
  rw [pre_wrong]
  change C.wrong p (correct l j _) = _
  rw [raw_to_letter]
  have a (v : Double G) : C.wrong p (phase p l v) = C.wrong p v := by
    cases l <;> simp [phase,signed]
  rw [a,amp,scale,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (by norm_num)]

theorem implements (C : Circuit D H n) (p : Bool) (x : H) :
    (compile C).wrong p x = C.wrong p x := by
  induction C with
  | read M => rfl
  | call T L R ih jh =>
    simp only [compile,wrong,decode,Fintype.sum_bool,if_true,Bool.false_eq_true,if_false,
      ih,jh,letter,Circuit.wrong]
    ring

theorem physical_minimum (D : Optics) (n : ℕ) :
    (∃ C : Circuit D Bit n, (compile C).error (front 1) 0 / 2 = Circuit.optimum D n) ∧
    ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (C : Raw D H n) (x : H),
      ‖x‖=1 → Circuit.optimum D n ≤ C.error x 0 / 2 := by
  obtain ⟨C,e⟩ := (one_qubit_optimum D n).1
  refine ⟨⟨C,?_⟩,fun C x hx => C.lower x hx⟩
  rw [error,implements,implements,← Circuit.separate,e]

end Quantum.Spin.Raw

end

/-! ## Printout -/

noncomputable section
open Real Finset Set
namespace Quantum.Spin.Raw
variable {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] {D : Optics} {n : ℕ}

def Fair : {H : Type} → [NormedAddCommGroup H] → [InnerProductSpace ℂ H] →
    {n : ℕ} → Raw D H n → Prop
  | _,_,_,_,@Raw.read _ _ _ _ _ _ _ _ => True
  | _,_,_,_,@Raw.call _ _ _ _ _ _ _ _ T F =>
    (∀ p l j x, ‖row D T p l j x‖^2 = ‖row D T p l (!j) x‖^2) ∧ (∀ l j, Fair (F l j))

lemma Fair.prepend (U : G →ₗᵢ[ℂ] H) (C : Raw D H n) (h : C.Fair) : (pre U C).Fair := by
  cases C with
  | read => trivial
  | call T F => exact ⟨fun p l j x => h.1 p l j (U x),h.2⟩

theorem fair (C : Circuit D H n) : (compile C).Fair := by
  induction C with
  | read => trivial
  | call T L R ih jh =>
    rw [compile,Fair]
    refine ⟨fun p l j x => by rw [sign_distribution,sign_distribution],fun l j => ?_⟩
    apply Fair.prepend;cases l <;> assumption

def likelihood (p : Bool) : {H : Type} → [NormedAddCommGroup H] → [InnerProductSpace ℂ H] →
    {n : ℕ} → Raw D H n → H → List (Bool × Bool) → ℝ
  | _,_,_,_,@Raw.read _ _ _ _ _ _ _ _,x,w => if w = [] then ‖x‖^2 else 0
  | _,_,_,_,@Raw.call _ _ _ _ _ _ _ _ _ _,x,[] => ‖x‖^2
  | _,_,_,_,@Raw.call _ _ _ _ _ _ _ _ T F,x,(l,j)::w => likelihood p (F l j) (row D T p l j x) w

lemma like_neg (C : Raw D H n) (p : Bool) (x : H) (w : List (Bool × Bool)) :
    C.likelihood p (-x) w = C.likelihood p x w := by
  induction C generalizing w with
  | read M => simp [likelihood]
  | call T F ih =>
    cases w with
    | nil => simp [likelihood]
    | cons z w =>
      obtain ⟨l,j⟩ := z
      have e : row D T p l j (-x) = -row D T p l j x := by simpa using row_smul D T p l j (-1) x
      rw [likelihood,likelihood,e,ih]

lemma like_sgn (C : Raw D H n) (p l j : Bool) (x : H) (w : List (Bool × Bool)) :
    C.likelihood p ((if l then id else sgn j) x) w = C.likelihood p x w := by
  cases l <;> cases j <;> simp [sgn,like_neg]

lemma child_zero (T : Prep H G) (F : Bool → Bool → Raw D G n) (x y : H) (i : ℕ)
    (hz : (call T F).defect x y (i+1) = 0) (l j : Bool) :
    (F l j).defect (part D T l j x y) (part D T l j y x) i = 0 := by
  rw [defect] at hz
  have z := (sum_eq_zero_iff_of_nonneg (fun l _ => sum_nonneg fun j _ =>
    (F l j).pos (part D T l j x y) (part D T l j y x) i)).mp hz l (mem_univ l)
  exact (sum_eq_zero_iff_of_nonneg (fun j _ =>
    (F l j).pos (part D T l j x y) (part D T l j y x) i)).mp z j (mem_univ j)

lemma printed (C : Raw D H n) (x y : H) (w : List (Bool × Bool)) (h : C.Fair)
    (m : ‖x+y‖^2 = ‖x-y‖^2) (z : ∀ i < n, C.defect x y i = 0) :
    C.likelihood true (x+y) w = C.likelihood false (x-y) w := by
  induction C generalizing w with
  | read M => simp only [likelihood,m]
  | @call n H G _ _ _ _ T F ih =>
    cases w with
    | nil => exact m
    | cons a w =>
      obtain ⟨l,j⟩ := a
      have q : T.loss x y = 0 := z 0 (by omega)
      have e : ‖row D T true l j (x+y)‖^2 = ‖row D T false l j (x-y)‖^2 := by
        rw [sign_swap q D l j,← h.1 false l j (x-y)]
      have k := halves D T l j x y
      rw [likelihood,likelihood,k.1,k.2,like_sgn,like_sgn]
      apply ih l j _ _ w (h.2 l j) _ (fun i hi => child_zero T F x y i (z (i+1) (by omega)) l j)
      rw [k.1,k.2] at e
      have q (l j : Bool) (u : G) : ‖(if l then id else sgn j) u‖ = ‖u‖ := by
        cases l <;> cases j <;> simp [sgn]
      simpa only [q] using e

theorem joint_printout (C : Circuit D H n) (x : H) (hx : ‖x‖=1)
    (e : C.error x 0 / 2 = Circuit.optimum D n) (w : List (Bool × Bool)) :
    (compile C).likelihood true x w = (compile C).likelihood false x w := by
  have a : (compile C).error x 0 / 2 = Circuit.optimum D n := by
    rw [error,implements,implements,← Circuit.separate,e]
  simpa only [add_zero,sub_zero] using printed (compile C) x 0 w (fair C) (by simp)
    (fun _ hi => (compile C).optimal_zero x hx a hi)

end Quantum.Spin.Raw

end
