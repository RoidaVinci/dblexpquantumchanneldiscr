import Quantum.Spin.Optimum.Attainment

/-! # Loss of a sign and the cost of restarting -/

/-! ## Loss -/

noncomputable section
open Real Set Finset
namespace Quantum.Spin
variable {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] {D : Optics} {n : ℕ}

def sgn (j : Bool) (u : H) := if j then u else -u

/-- The physical rows in (1), including the probability of each sign.
`l=true` denotes agreement and `p=true` denotes Z first. -/
def row (D : Optics) (T : Prep H G) (p l j : Bool) (u : H) :=
  if l then amp (1/2) (amp D.r (T.c u) + sgn j (T.a u))
  else amp (1/2) (amp D.t (T.c u) + sgn j (sgn p (T.b u)))

lemma sign_mass (x y : H) : (∑ j : Bool, ‖amp (1/2) (x + sgn j y)‖^2) = ‖x‖^2 + ‖y‖^2 := by
  rw [Fintype.sum_bool,amp_sq (by norm_num),amp_sq (by norm_num)]
  simp only [sgn,if_true,Bool.false_eq_true,if_false,← sub_eq_add_neg,@norm_add_sq ℂ,@norm_sub_sq ℂ]
  ring

theorem row_mass (D : Optics) (T : Prep H G) (p : Bool) (x : H) :
    (∑ l : Bool, ∑ j : Bool, ‖row D T p l j x‖^2) = ‖x‖^2 := by
  rw [Fintype.sum_bool]
  simp only [row,if_true,Bool.false_eq_true,if_false,sign_mass,amp_sq D.hr.le,amp_sq D.ht.le]
  have h : ‖sgn p (T.b x)‖ = ‖T.b x‖ := by cases p <;> simp [sgn]
  rw [h]
  linarith only [T.mass x,congrArg (fun z => z*‖T.c x‖^2) D.total]

lemma aligned {T : Prep H G} {x y : H} (h : T.loss x y = 0) :
    T.c (x+y) = T.c (x-y) ∧ T.b (x+y) = T.b (x-y) ∧ T.a (x+y) = -T.a (x-y) := by
  unfold Prep.loss at h
  have a : T.a x = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖T.b y‖,sq_nonneg ‖T.c y‖])
  have b : T.b y = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖T.a x‖,sq_nonneg ‖T.c y‖])
  have c : T.c y = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖T.a x‖,sq_nonneg ‖T.b y‖])
  simp [map_add,map_sub,a,b,c]

theorem sign_swap {T : Prep H G} {x y : H} (h : T.loss x y = 0) (D : Optics) (l j : Bool) :
    row D T true l j (x+y) = row D T false l (!j) (x-y) := by
  obtain ⟨c,b,a⟩ := aligned h
  cases l <;> cases j <;> simp only [row,c,b,a,sgn,Bool.not_true,Bool.not_false,
    Bool.false_eq_true,if_false,if_true,neg_neg]

namespace Circuit

/-- At any chosen depth require a property on every preceding letter history. -/
def AtCall (P : ∀ {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G], Prep H G → H → H → Prop) :
    {H : Type} → [NormedAddCommGroup H] → [InnerProductSpace ℂ H] →
    {n : ℕ} → Circuit D H n → H → H → ℕ → Prop
  | _,_,_,_,@Circuit.read _ _ _ _ _ _ _ _,_,_,_ => True
  | _,_,_,_,@Circuit.call _ _ _ _ _ _ _ _ T _ _,x,y,0 => P T x y
  | _,_,_,_,@Circuit.call _ _ _ _ _ _ _ _ T L R,x,y,i+1 =>
      AtCall P L (T.A D x) (T.A D y) i ∧ AtCall P R (T.B D x y) (T.B D y x) i

theorem symmetry (C : Circuit D H n) (x y : H) (i : ℕ) (hz : C.defect x y i = 0) :
    AtCall (fun T u v => ∀ l j, row D T true l j (u+v) = row D T false l (!j) (u-v)) C x y i := by
  induction C generalizing i with
  | read => trivial
  | call T L R ih jh =>
    cases i with
    | zero => exact sign_swap hz D
    | succ i =>
      rw [defect] at hz
      have ha := L.pos (T.A D x) (T.A D y) i
      have hb := R.pos (T.B D x y) (T.B D y x) i
      exact ⟨ih _ _ i (by linarith),jh _ _ i (by linarith)⟩

theorem common_lower (C : Circuit D H n) (x : H) : (sheet D n).q * ‖x‖^2 ≤ C.error x 0 := by
  have g := C.gram x 0
  rw [norm_zero,zero_pow (by decide : 2 ≠ 0)] at g
  have l (s : ℝ) (hs : s ∈ Ico 0 (sheet D n).q) : s*‖x‖^2 ≤ C.error x 0 := by
    have b := g.bound ((sheet D n).cert _ hs)
    have h := mul_nonneg (mul_nonneg (div_nonneg (show 0 ≤ 2*D.t by linarith [D.ht]) D.hr.le) hs.1) g.nonneg
    linarith only [b,h]
  have hc := closure_minimal (show Ico 0 (sheet D n).q ⊆ {s : ℝ | s*‖x‖^2 ≤ C.error x 0}
    from fun x hx => l _ hx) (isClosed_le (continuous_id.mul continuous_const) continuous_const)
  rw [closure_Ico (sheet D n).pos.ne] at hc
  exact hc (right_mem_Icc.mpr (sheet D n).pos.le)

/-- Conditional errors on a single input, for the two physical settings. -/
def wrong (p : Bool) : {H : Type} → [NormedAddCommGroup H] → [InnerProductSpace ℂ H] →
    {n : ℕ} → Circuit D H n → H → ℝ
  | _,_,_,_,@Circuit.read _ _ _ _ _ _ _ M,x => if p then ‖(M x).snd‖^2 else ‖(M x).fst‖^2
  | _,_,_,_,@Circuit.call _ _ _ _ _ _ _ _ T L R,x =>
    wrong p L (T.A D x) + wrong p R (both (T.b x) (sgn p (amp D.t (T.c x))))

theorem separate (C : Circuit D H n) (x y : H) :
    C.error x y = wrong true C (x+y) + wrong false C (x-y) := by
  induction C with
  | read M => rfl
  | call T L R ih jh =>
    rw [error,ih,jh,wrong,wrong,add_add_add_comm]
    simp only [Prep.A,Prep.B,sgn,if_true,Bool.false_eq_true,if_false,map_add,map_sub,
      amp,smul_add,smul_sub,neg_sub]
    have h : both (T.b x) ((↑(√D.t):ℂ) • T.c y) + both (T.b y) ((↑(√D.t):ℂ) • T.c x) =
        both (T.b x+T.b y) ((↑(√D.t):ℂ) • T.c x + (↑(√D.t):ℂ) • T.c y) := by
      rw [add_comm ((↑(√D.t):ℂ) • T.c x)]; rfl
    rw [h]
    rfl

/-- One lost sign, before any control. The surviving letter selects a
continuation. The same continuation acts on both hidden signs. -/
def afterLoss (T : Prep H G) (x y : H) (V : Bool → Circuit D G n) :=
  ∑ l : Bool, ∑ j : Bool, (wrong true (V l) (row D T true l j (x+y)) +
    wrong false (V l) (row D T false l j (x-y)))

lemma loss_lower {T : Prep H G} {x y : H} (hz : T.loss x y = 0) (V : Bool → Circuit D G n) :
    (sheet D n).q*(‖x‖^2+‖y‖^2) ≤ afterLoss T x y V := by
  have mass : ‖x+y‖^2 = ‖x‖^2+‖y‖^2 := by
    have a := row_mass D T true (x+y)
    simp_rw [sign_swap hz D] at a
    have b := row_mass D T false (x-y)
    simp only [Fintype.sum_bool,Bool.not_true,Bool.not_false] at a b
    rw [@norm_add_sq ℂ] at a ⊢
    rw [@norm_sub_sq ℂ] at b
    linarith only [a,b]
  rw [← mass,← row_mass D T true (x+y),afterLoss,mul_sum]
  apply sum_le_sum
  intro l _
  rw [mul_sum,Fintype.sum_bool,Fintype.sum_bool]
  have h (j : Bool) := (V l).common_lower (row D T true l j (x+y))
  simp only [separate,add_zero,sub_zero] at h
  have p := h true
  have q := h false
  simp only [sign_swap hz D,Bool.not_true,Bool.not_false] at p q ⊢
  linarith only [p,q]

end Circuit
end Quantum.Spin

end

/-! ## Restart -/

noncomputable section
open Real Set Finset
namespace Quantum.Spin.Circuit
variable {D : Optics} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {n i : ℕ} {e : ℝ}

/-- A strategy that first follows C, then loses the sign (counting calls
from zero). The continuation can retain everything or prepare a new state.
It may depend on all earlier letters and on the surviving current letter. -/
inductive Recovery {D : Optics} : {H : Type} → [NormedAddCommGroup H] →
    [InnerProductSpace ℂ H] → {n : ℕ} → Circuit D H n → H → H → ℕ → ℝ → Prop
  | use {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [NormedAddCommGroup G] [InnerProductSpace ℂ G] {n : ℕ} {T : Prep H G}
      {L R : Circuit D (Double G) n} {x y : H} (V : Bool → Circuit D G n) :
      Recovery (.call T L R) x y 0 (afterLoss T x y V)
  | fresh {H G K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [NormedAddCommGroup G] [InnerProductSpace ℂ G] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
      {n : ℕ} {T : Prep H G} {L R : Circuit D (Double G) n} {x y : H}
      (V : Circuit D K n) (z : K) (hz : ‖z‖ = 1) : Recovery (.call T L R) x y 0
        (‖x+y‖^2*wrong true V z + ‖x-y‖^2*wrong false V z)
  | later {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [NormedAddCommGroup G] [InnerProductSpace ℂ G] {n i : ℕ} {T : Prep H G}
      {L R : Circuit D (Double G) n} {x y : H} {a b : ℝ}
      (left : Recovery L (T.A D x) (T.A D y) i a)
      (right : Recovery R (T.B D x y) (T.B D y x) i b) : Recovery (.call T L R) x y (i+1) (a+b)

lemma masses {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    {T : Prep H G} {x y : H} (h : T.loss x y = 0) :
    ‖x+y‖^2 = ‖x‖^2+‖y‖^2 ∧ ‖x-y‖^2 = ‖x‖^2+‖y‖^2 := by
  obtain ⟨c,b,a⟩ := aligned h
  have l := T.mass (x+y)
  rw [c,b,a,norm_neg,T.mass] at l
  rw [@norm_add_sq ℂ,@norm_sub_sq ℂ] at l ⊢
  constructor <;> linarith only [l]

theorem Recovery.lower {C : Circuit D H n} {x y : H} (R : Recovery C x y i e)
    (h : C.defect x y i = 0) : (sheet D (n-(i+1))).q*(‖x‖^2+‖y‖^2) ≤ e := by
  induction R with
  | use V => exact loss_lower h V
  | fresh V z hz =>
    rw [defect] at h
    have eq : V.error z 0 = wrong true V z + wrong false V z := by
      rw [separate,add_zero,sub_zero]
    rw [(masses h).1,(masses h).2,← mul_add,← eq,mul_comm]
    have u := V.common_lower z
    rw [hz,one_pow,mul_one] at u
    exact mul_le_mul_of_nonneg_left u (by positivity)
  | @later H G _ _ _ _ n i T L R x y a b _ _ ih jh =>
    rw [defect] at h
    have ha := L.pos (T.A D x) (T.A D y) i
    have hb := R.pos (T.B D x y) (T.B D y x) i
    rw [Nat.succ_sub_succ_eq_sub,← T.conserve D x y,mul_add]
    exact add_le_add (ih (by linarith)) (jh (by linarith))

theorem fresh_optimum (C : Circuit D H n) (x y : H) (hi : i < n) (h : C.defect x y i = 0) :
    Recovery C x y i ((sheet D (n-(i+1))).q*(‖x‖^2+‖y‖^2)) := by
  induction C generalizing i with
  | read => omega
  | @call n H G _ _ _ _ T L R ih jh =>
    cases i with
    | zero =>
      obtain ⟨V,v⟩ := (optimalPolicy D n).circuit
      have z : back 0 = 0 := by apply WithLp.ofLp_injective 2; simp [back,both]
      rw [z,separate,add_zero,sub_zero] at v
      have unit : ‖front 1‖ = 1 := by
        apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
        simp [front]
      rw [defect] at h
      convert Recovery.fresh (T:=T) (L:=L) (R:=R) (x:=x) (y:=y) V (front 1) unit using 1
      rw [(masses h).1,(masses h).2,← mul_add,v,mul_comm]
      rfl
    | succ j =>
      rw [defect] at h
      have ha := L.pos (T.A D x) (T.A D y) j
      have hb := R.pos (T.B D x y) (T.B D y x) j
      rw [Nat.succ_sub_succ_eq_sub,← T.conserve D x y,mul_add]
      exact .later (ih _ _ (Nat.lt_of_succ_lt_succ hi) (by linarith))
        (jh _ _ (Nat.lt_of_succ_lt_succ hi) (by linarith))

/-- Equation (B8). `i` is the zero-based index of the missing sign. -/
theorem restart (C : Circuit D H n) (x : H) (hx : ‖x‖ = 1)
    (he : C.error x 0 / 2 = optimum D n) (hi : i < n) :
    IsLeast {p | ∃ e, Recovery C x 0 i e ∧ p=e/2} (optimum D (n-(i+1))) := by
  have z := C.optimal_zero x hx he hi
  have w := C.fresh_optimum x 0 hi z
  simp only [hx,one_pow,norm_zero,zero_pow (by decide : 2 ≠ 0),add_zero,mul_one] at w
  refine ⟨⟨_,w,rfl⟩,?_⟩
  rintro p ⟨e,g,rfl⟩
  have l := g.lower z
  simp only [hx,one_pow,norm_zero,zero_pow (by decide : 2 ≠ 0),add_zero,mul_one] at l
  exact div_le_div_of_nonneg_right l (by norm_num)

theorem last_sign (C : Circuit D H (n+1)) (x : H) (hx : ‖x‖ = 1)
    (he : C.error x 0 / 2 = optimum D (n+1)) :
    IsLeast {p | ∃ e, Recovery C x 0 n e ∧ p=e/2} (1/2:ℝ) := by
  have h := C.restart x hx he (Nat.lt_succ_self n)
  rw [Nat.sub_self] at h
  exact h

end Quantum.Spin.Circuit

end
