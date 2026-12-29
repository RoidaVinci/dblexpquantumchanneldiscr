import Quantum.Spin.Records.TracePenalty

/-! # Recovery and final decoding with four outcomes -/

/-! ## Raw Recovery -/

noncomputable section
open Real Finset Set
namespace Quantum.Spin.Raw
variable {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] {D : Optics} {n i : ℕ}

lemma common (C : Raw D H n) (x : H) :
    (sheet D n).q*‖x‖^2 ≤ C.wrong true x + C.wrong false x := by
  have g := C.gram x 0
  rw [norm_zero,zero_pow (by decide : 2 ≠ 0),error,add_zero,sub_zero] at g
  have low (s : ℝ) (hs : s ∈ Ico 0 (sheet D n).q) : s*‖x‖^2 ≤ C.wrong true x + C.wrong false x := by
    have h := mul_nonneg (mul_nonneg (div_nonneg (show 0 ≤ 2*D.t by linarith [D.ht]) D.hr.le) hs.1) g.nonneg
    linarith only [g.bound ((sheet D n).cert _ hs),h]
  have hc := closure_minimal (show Ico 0 (sheet D n).q ⊆ {s | s*‖x‖^2 ≤ C.wrong true x + C.wrong false x}
    from fun x hx => low _ hx) (isClosed_le (continuous_id.mul continuous_const) continuous_const)
  rw [closure_Ico (sheet D n).pos.ne] at hc
  exact hc (right_mem_Icc.mpr (sheet D n).pos.le)

def lost (T : Prep H G) (x y : H) (V : Bool → Raw D G n) :=
  ∑ l, ∑ j, ((V l).wrong true (row D T true l j (x+y)) + (V l).wrong false (row D T false l j (x-y)))

lemma lost_lower {T : Prep H G} {x y : H} (h : T.loss x y = 0) (V : Bool → Raw D G n) :
    (sheet D n).q*(‖x‖^2+‖y‖^2) ≤ lost T x y V := by
  rw [← (Circuit.masses h).1,← row_mass D T true (x+y),lost,mul_sum]
  apply sum_le_sum;intro l _
  rw [mul_sum,Fintype.sum_bool,Fintype.sum_bool]
  have a := (V l).common (row D T true l true (x+y))
  have b := (V l).common (row D T true l false (x+y))
  simp only [sign_swap h D,Bool.not_true,Bool.not_false] at a b ⊢
  linarith only [a,b]

inductive Recover {D : Optics} : {H : Type} → [NormedAddCommGroup H] →
    [InnerProductSpace ℂ H] → {n : ℕ} → Raw D H n → H → H → ℕ → ℝ → Prop
  | use {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [NormedAddCommGroup G] [InnerProductSpace ℂ G] {n : ℕ} {T : Prep H G}
      {F : Bool → Bool → Raw D G n} {x y : H} (V : Bool → Raw D G n) :
      Recover (.call T F) x y 0 (lost T x y V)
  | fresh {H G K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [NormedAddCommGroup G] [InnerProductSpace ℂ G] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
      {n : ℕ} {T : Prep H G} {F : Bool → Bool → Raw D G n} {x y : H}
      (V : Raw D K n) (z : K) (hz : ‖z‖=1) : Recover (.call T F) x y 0
        (‖x+y‖^2*V.wrong true z + ‖x-y‖^2*V.wrong false z)
  | later {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [NormedAddCommGroup G] [InnerProductSpace ℂ G] {n i : ℕ} {T : Prep H G}
      {F : Bool → Bool → Raw D G n} {x y : H} {e : Bool → Bool → ℝ}
      (children : ∀ l j, Recover (F l j) (part D T l j x y) (part D T l j y x) i (e l j)) :
      Recover (.call T F) x y (i+1) (∑ l, ∑ j, e l j)

theorem Recover.bound {C : Raw D H n} {x y : H} {e : ℝ} (g : Recover C x y i e)
    (h : C.defect x y i = 0) : (sheet D (n-(i+1))).q*(‖x‖^2+‖y‖^2) ≤ e := by
  induction g with
  | use V => exact lost_lower h V
  | fresh V z hz =>
    rw [defect] at h
    rw [(Circuit.masses h).1,(Circuit.masses h).2,← mul_add,mul_comm]
    have u := V.common z
    rw [hz,one_pow,mul_one] at u
    exact mul_le_mul_of_nonneg_left u (by positivity)
  | @later H G _ _ _ _ n i T F x y e _ ih =>
    rw [Nat.succ_sub_succ_eq_sub,← conserve D T x y,mul_sum]
    apply sum_le_sum;intro l _;rw [mul_sum]
    exact sum_le_sum fun j _ => ih l j (child_zero T F x y i h l j)

theorem reset_optimal (C : Raw D H n) (x y : H) (hi : i < n) (h : C.defect x y i = 0) :
    Recover C x y i ((sheet D (n-(i+1))).q*(‖x‖^2+‖y‖^2)) := by
  induction C generalizing i with
  | read => omega
  | @call n H G _ _ _ _ T F ih =>
    cases i with
    | zero =>
      obtain ⟨V,v⟩ := (physical_minimum D n).1
      have unit : ‖front 1‖ = 1 := by
        apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp;simp [front]
      rw [defect] at h
      have k := Recover.fresh (T:=T) (F:=F) (x:=x) (y:=y) (compile V) (front 1) unit
      rw [(Circuit.masses h).1,(Circuit.masses h).2,← mul_add,mul_comm] at k
      rw [error,add_zero,sub_zero,Circuit.optimum] at v
      rw [show (compile V).wrong true (front 1)+(compile V).wrong false (front 1) =
        (sheet D n).q by linarith only [v]] at k
      exact k
    | succ i =>
      rw [Nat.succ_sub_succ_eq_sub,← conserve D T x y,mul_sum]
      simp only [mul_sum]
      exact .later (fun l j => ih l j _ _ (Nat.lt_of_succ_lt_succ hi) (child_zero T F x y i h l j))

theorem restart (C : Raw D H n) (x : H) (hx : ‖x‖ = 1)
    (he : C.error x 0 / 2 = Circuit.optimum D n) (hi : i < n) :
    IsLeast {p | ∃ e, Recover C x 0 i e ∧ p=e/2} (Circuit.optimum D (n-(i+1))) := by
  have z := C.optimal_zero x hx he hi
  have w := C.reset_optimal x 0 hi z
  simp only [hx,one_pow,norm_zero,zero_pow (by decide : 2 ≠ 0),add_zero,mul_one] at w
  refine ⟨⟨_,w,rfl⟩,?_⟩
  rintro p ⟨e,g,rfl⟩
  have l := g.bound z
  simp only [hx,one_pow,norm_zero,zero_pow (by decide : 2 ≠ 0),add_zero,mul_one] at l
  exact div_le_div_of_nonneg_right l (by norm_num)

end Quantum.Spin.Raw

end

/-! ## Raw Flip -/

noncomputable section
open Real Finset Set
namespace Quantum.Spin.Raw
variable {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] {D : Optics} {n : ℕ}

/-- Replace just the final readout, with all earlier probes fixed. -/
inductive Decodes {D : Optics} : {H : Type} → [NormedAddCommGroup H] →
    [InnerProductSpace ℂ H] → {n : ℕ} → Raw D H n → Raw D H n → Prop
  | here {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [NormedAddCommGroup G] [InnerProductSpace ℂ G] {T : Prep H G}
      {F V : Bool → Bool → Raw D G 0} : Decodes (.call T F) (.call T V)
  | later {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [NormedAddCommGroup G] [InnerProductSpace ℂ G] {n : ℕ} {T : Prep H G}
      {F V : Bool → Bool → Raw D G (n+1)} (child : ∀ l j, Decodes (F l j) (V l j)) :
      Decodes (.call T F) (.call T V)

theorem same (C : Raw D H (n+1)) : Decodes C C := by
  induction n generalizing H with
  | zero => cases C; exact .here
  | succ n ih => cases C; exact .later (fun l j => ih _)

def reverseLast : {H : Type} → [NormedAddCommGroup H] → [InnerProductSpace ℂ H] →
    {n : ℕ} → Raw D H n → Raw D H n
  | _,_,_,_,@Raw.read _ _ _ _ _ _ _ M => .read M
  | _,_,_,_,@Raw.call _ 0 _ _ _ _ _ _ T F => .call T (fun l j => F l (!j))
  | _,_,_,_,@Raw.call _ (_+1) _ _ _ _ _ _ T F => .call T (fun l j => reverseLast (F l j))

lemma terminal (V : Raw D G 0) (z : G) : V.wrong true z + V.wrong false z = ‖z‖^2 := by
  cases V with
  | read M => exact Circuit.fail_sum M z

lemma complement {T : Prep H G} (V : Bool → Bool → Raw D G 0) {x y : H} (h : T.loss x y = 0) :
    (call T V).error x y + (call T V).reverseLast.error x y = 2*(‖x‖^2+‖y‖^2) := by
  rw [← (Circuit.masses h).2,← row_mass D T false (x-y),error,error,reverseLast,
    wrong,wrong,wrong,wrong,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib,mul_sum]
  apply sum_congr rfl;intro l _
  simp only [Fintype.sum_bool,sign_swap h D,Bool.not_true,Bool.not_false]
  linarith only [terminal (V l true) (row D T false l true (x-y)),
    terminal (V l true) (row D T false l false (x-y)),terminal (V l false) (row D T false l true (x-y)),
    terminal (V l false) (row D T false l false (x-y))]

theorem Decodes.swap {C V : Raw D H n} (k : Decodes C V) (x y : H)
    (z : C.defect x y (n-1) = 0) : V.error x y + V.reverseLast.error x y = 2*(‖x‖^2+‖y‖^2) := by
  induction k with
  | here => exact complement _ z
  | @later H G _ _ _ _ n T F V _ ih =>
    rw [reverseLast,error_step,error_step,← sum_add_distrib,← conserve D T x y,mul_sum]
    apply sum_congr rfl;intro l _
    rw [← sum_add_distrib,mul_sum]
    exact sum_congr rfl fun j _ => ih l j _ _ (child_zero T F x y n z l j)

def noisy (C : Raw D H n) (x : H) (p : ℝ) :=
  {r | ∃ V, Decodes C V ∧ r=((1-p)*V.error x 0 + p*V.reverseLast.error x 0)/2}

theorem sign_noise (C : Raw D H (n+1)) (x : H) (hx : ‖x‖=1)
    (he : C.error x 0 / 2 = Circuit.optimum D (n+1)) {p : ℝ} (hp : p ∈ Icc (0:ℝ) (1/2)) :
    IsLeast (noisy C x p) (p+(1-2*p)*Circuit.optimum D (n+1)) := by
  have eq (V : Raw D H (n+1)) (h : Decodes C V) :
      ((1-p)*V.error x 0 + p*V.reverseLast.error x 0)/2 = p+(1-2*p)*(V.error x 0/2) := by
    have a := h.swap x 0 (C.optimal_zero x hx he (Nat.lt_succ_self n))
    simp only [hx,one_pow,norm_zero,zero_pow (by decide : 2≠0),add_zero] at a
    linear_combination p/2*a
  refine ⟨⟨C,same C,by rw [eq C (same C),he]⟩,?_⟩
  rintro _ ⟨V,h,rfl⟩
  rw [eq V h]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (V.lower x hx) (by linarith [hp.2])) _

end Quantum.Spin.Raw

end
