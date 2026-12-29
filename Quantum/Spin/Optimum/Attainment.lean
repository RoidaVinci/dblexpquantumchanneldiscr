import Quantum.Spin.Optimum.Circuits

/-! # Attaining the bound with one qubit -/

/-! ## Attain -/

noncomputable section
open Real Set
open scoped InnerProductSpace
namespace Quantum.Spin

abbrev Bit := Double ℂ
def front (p : ℝ) : Bit := both (↑(√p)) 0
def back (p : ℝ) : Bit := both 0 (↑(√p))

def encoder (a b : ℝ) (ab : a^2+b^2 = 1) : Prep Bit ℂ where
  c := { toFun x := (a:ℂ)*x.fst, map_add' := by intros; simp [mul_add]
         map_smul' := by intros; simp [mul_left_comm] }
  b := { toFun x := (b:ℂ)*x.fst, map_add' := by intros; simp [mul_add]
         map_smul' := by intros; simp [mul_left_comm] }
  a := { toFun x := x.snd, map_add' := by intros; rfl, map_smul' := by intros; rfl }
  mass x := by
    simp only [LinearMap.coe_mk,AddHom.coe_mk,norm_mul,mul_pow,Complex.norm_real,
      Real.norm_eq_abs,sq_abs,WithLp.prod_norm_sq_eq_of_L2]
    linear_combination ‖x.fst‖^2 * ab

def Xbasis : Bit →ₗᵢ[ℂ] Double ℂ where
  toFun x := both (amp (1/2) (x.fst+x.snd)) (amp (1/2) (x.fst-x.snd))
  map_add' := by
    intros; apply WithLp.ofLp_injective 2; simp [both,amp,mul_add,mul_sub]; constructor <;> ring
  map_smul' := by
    intros; apply WithLp.ofLp_injective 2; simp [both,amp]; constructor <;> ring
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖both (amp (1/2) (x.fst+x.snd)) (amp (1/2) (x.fst-x.snd))‖^2 = ‖x‖^2
    rw [both_norm,amp_sq (by norm_num),amp_sq (by norm_num),WithLp.prod_norm_sq_eq_of_L2 x]
    rw [@norm_add_sq ℂ,@norm_sub_sq ℂ]; ring

theorem Xerror (p m : ℝ) : readError Xbasis (front p) (back m) = (√p-√m)^2 := by
  change ‖amp (1/2) ((↑(√p):ℂ)+0-(0+↑(√m)))‖^2+
    ‖amp (1/2) ((↑(√p):ℂ)-0+(0-↑(√m)))‖^2 = _
  simp only [amp_sq (by norm_num : 0 ≤ (1:ℝ)/2),add_zero,zero_add,zero_sub,sub_zero,
    ← sub_eq_add_neg,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  ring

lemma splitWeights {c b p : ℝ} (hc : 0 ≤ c) (hb : 0 ≤ b) (eq : c+b=p) :
    ∃ a d : ℝ, a^2+d^2=1 ∧ a*√p=√c ∧ d*√p=√b := by
  rcases (show 0 ≤ p by linarith).eq_or_lt with e|e
  · have u : c = 0 := by linarith
    have v : b = 0 := by linarith
    exact ⟨1,0,by norm_num,by simp [← e,u],by simp [v]⟩
  · refine ⟨√c/√p,√b/√p,?_,div_mul_cancel₀ _ (by positivity),div_mul_cancel₀ _ (by positivity)⟩
    rw [div_pow,div_pow,Real.sq_sqrt hc,Real.sq_sqrt hb,Real.sq_sqrt e.le,← add_div,eq,div_self e.ne']

variable {D : Optics} {n : ℕ} {p m e : ℝ}

/-- No hidden increase in inter-call dimension. Every child has type `Bit`. -/
theorem Play.circuit (h : Play D n p m e) :
    ∃ C : Circuit D Bit n, C.error (front p) (back m) = e := by
  induction h with
  | read hp hm => exact ⟨.read Xbasis,Xerror _ _⟩
  | @step n p m c b x y hc hb hm eq _ _ ih jh =>
    obtain ⟨L,hL⟩ := ih
    obtain ⟨R,hR⟩ := jh
    obtain ⟨a,d,ad,ac,db⟩ := splitWeights hc hb eq
    let T := encoder a d ad
    have ca : (a:ℂ)*↑(√p)=↑(√c) := by exact_mod_cast ac
    have bd : (d:ℂ)*↑(√p)=↑(√b) := by exact_mod_cast db
    have l : T.A D (front p) = front (D.r*c) := by
      simp [Prep.A,front,T,encoder,both,amp,ca,Real.sqrt_mul D.hr.le]
      rfl
    have l' : T.A D (back m) = back m := by simp [Prep.A,back,T,encoder,both,amp]; rfl
    have r : T.B D (front p) (back m) = front b := by
      simp [Prep.B,front,back,T,encoder,both,amp,bd]
    have r' : T.B D (back m) (front p) = back (D.t*c) := by
      simp [Prep.B,front,back,T,encoder,both,amp,ca,Real.sqrt_mul D.ht.le]
    exact ⟨.call T L R,by rw [Circuit.error,l,l',r,r',hL,hR]⟩

theorem one_qubit_optimum (D : Optics) (n : ℕ) :
    (∃ C : Circuit D Bit n, C.error (front 1) 0 / 2 = Circuit.optimum D n) ∧
    ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      (C : Circuit D H n) (x : H), ‖x‖ = 1 → Circuit.optimum D n ≤ C.error x 0 / 2 := by
  obtain ⟨C,h⟩ := (optimalPolicy D n).circuit
  have z : back 0 = 0 := by apply WithLp.ofLp_injective 2; simp [back,both]
  rw [z] at h
  refine ⟨⟨C,by rw [h]; rfl⟩,?_⟩
  intro H _ _ V x hx
  have g := V.gram x 0
  rw [hx,one_pow,norm_zero,zero_pow (by decide : 2 ≠ 0)] at g
  exact div_le_div_of_nonneg_right ((exact_optimum D n).1.2 ⟨_,g⟩) (by norm_num)

end Quantum.Spin

end

/-! ## Evidence -/

noncomputable section
open Real Set Finset
open scoped InnerProductSpace
namespace Quantum.Spin

variable {H G K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {D : Optics} {n : ℕ}

/-- A binary experiment read by an arbitrary dilation. Centering makes
the biases additive even when the two branch probabilities differ. -/
def bias (M : H →ₗᵢ[ℂ] Double G) (x y : H) :=
  ((‖(M (x+y)).fst‖^2-‖(M (x+y)).snd‖^2) -
   (‖(M (x-y)).fst‖^2-‖(M (x-y)).snd‖^2))/2

lemma bias_le (M : H →ₗᵢ[ℂ] Double G) (x y : H) :
    (bias M x y)^2 ≤ 4*‖x‖^2*‖y‖^2 := by
  let z := both (M y).fst (-(M y).snd)
  have nz : ‖z‖^2 = ‖y‖^2 := by
    unfold z
    rw [both_norm,norm_neg,← WithLp.prod_norm_sq_eq_of_L2 (M y),M.norm_map]
  have h : bias M x y = 2 * (⟪M x,z⟫_ℂ).re := by
    rw [bias,map_add,map_sub,WithLp.prod_inner_apply,Complex.add_re]
    change ((‖(M x).fst+(M y).fst‖^2-‖(M x).snd+(M y).snd‖^2) -
      (‖(M x).fst-(M y).fst‖^2-‖(M x).snd-(M y).snd‖^2))/2 =
      2*((⟪(M x).fst,(M y).fst⟫_ℂ).re + (⟪(M x).snd,-(M y).snd⟫_ℂ).re)
    simp only [@norm_add_sq ℂ,@norm_sub_sq ℂ,inner_neg_right,Complex.neg_re]
    ring_nf
    rfl
  have l := (Complex.abs_re_le_norm ⟪M x,z⟫_ℂ).trans (norm_inner_le_norm _ _)
  have u := pow_le_pow_left₀ (abs_nonneg _) l 2
  rw [sq_abs,mul_pow,nz,M.norm_map] at u
  rw [h]; nlinarith only [u]

structure Cone (p m d : ℝ) : Prop where
  hp : 0 ≤ p
  hm : 0 ≤ m
  sq : d^2 ≤ 4*p*m

lemma Cone.add {p m d u v e : ℝ} (a : Cone p m d) (b : Cone u v e) :
    Cone (p+u) (m+v) (d+e) := by
  refine ⟨add_nonneg a.hp b.hp,add_nonneg a.hm b.hm,?_⟩
  have g := mul_le_mul a.sq b.sq (sq_nonneg _) (by have := a.hp; have := a.hm; positivity)
  have hi : 0 ≤ 2*(p*v+u*m) := by
    linarith [mul_nonneg a.hp b.hm, mul_nonneg b.hp a.hm]
  have h : d*e ≤ 2*(p*v+u*m) := by
    apply le_of_sq_le_sq _ hi
    nlinarith only [g,sq_nonneg (p*v-u*m)]
  nlinarith only [h,a.sq,b.sq]

abbrev Triple (G : Type) := WithLp 2 (Double G × G)
def keep (T : Prep H G) (x y : H) : Triple G := both₃ (T.c x) (T.b x) (T.a y)
  where both₃ (c b a : G) : Triple G := WithLp.toLp 2 (both c b,a)

lemma keep_sq (T : Prep H G) (x y : H) : ‖keep T x y‖^2 = ‖T.c x‖^2+‖T.b x‖^2+‖T.a y‖^2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  exact congrArg (· + ‖T.a y‖^2) (both_norm _ _)

namespace Circuit

/-- At the requested depth each history may use its own binary test on the
joint purification, after compensating the minus preparation by J. This
includes any test on the systems outside the probe. -/
inductive Watch {D : Optics} : {H : Type} → [NormedAddCommGroup H] →
    [InnerProductSpace ℂ H] → {n : ℕ} → Circuit D H n → H → H → ℕ → ℝ → Prop
  | here {H G K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [NormedAddCommGroup G] [InnerProductSpace ℂ G] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
      {n : ℕ} {T : Prep H G} {L R : Circuit D (Double G) n} {x y : H}
      (M : Triple G →ₗᵢ[ℂ] Double K) :
      Watch (.call T L R) x y 0 (bias M (keep T x y) (keep T y x))
  | later {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [NormedAddCommGroup G] [InnerProductSpace ℂ G] {n i : ℕ} {T : Prep H G}
      {L R : Circuit D (Double G) n} {x y : H} {a b : ℝ}
      (left : Watch L (T.A D x) (T.A D y) i a)
      (right : Watch R (T.B D x y) (T.B D y x) i b) : Watch (.call T L R) x y (i+1) (a+b)

theorem Watch.cone {C : Circuit D H n} {x y : H} {i : ℕ} {d : ℝ} (h : Watch C x y i d) :
    Cone (‖x‖^2+‖y‖^2-C.defect x y i) (C.defect x y i) d := by
  induction h with
  | @here H G K _ _ _ _ _ _ n T L R x y M =>
    have eq : ‖x‖^2+‖y‖^2-T.loss x y = ‖keep T x y‖^2 := by
      rw [keep_sq,Prep.loss]; linarith only [T.mass x,T.mass y]
    have e : T.loss x y = ‖keep T y x‖^2 := by rw [keep_sq,Prep.loss]; ring
    rw [defect,eq,e]
    exact ⟨sq_nonneg _,sq_nonneg _,bias_le _ _ _⟩
  | @later H G _ _ _ _ n i T L R x y a b l r ih jh =>
    rw [defect,← T.conserve D x y,add_sub_add_comm]
    exact ih.add jh

def observed (C : Circuit D H n) (x : H) (i : ℕ) :=
  sSup (insert 0 {d : ℝ | Watch C x 0 i d})

lemma observed_sq (C : Circuit D H n) (x : H) (hx : ‖x‖=1) (i : ℕ) :
    (C.observed x i)^2 ≤ 4*(1-C.defect x 0 i)*(C.defect x 0 i) ∨ C.observed x i = 0 := by
  let S := insert 0 {d : ℝ | Watch C x 0 i d}
  by_cases w : ∃ d, Watch C x 0 i d
  · obtain ⟨d,h⟩ := w
    have bd (e : ℝ) (g : Watch C x 0 i e) : e^2 ≤ 4*(1-C.defect x 0 i)*(C.defect x 0 i) := by
      simpa [hx] using g.cone.sq
    have hp := (sq_nonneg d).trans (bd _ h)
    have sub : S ⊆ Icc (-√(4*(1-C.defect x 0 i)*(C.defect x 0 i)))
        (√(4*(1-C.defect x 0 i)*(C.defect x 0 i))) := by
      intro e he
      apply abs_le.mp
      rw [Real.le_sqrt (abs_nonneg _) hp,sq_abs]
      rcases he with rfl|g
      · simpa using hp
      · exact bd _ g
    have h0 : (0:ℝ) ∈ S := mem_insert _ _
    have u := csSup_le (show S.Nonempty from ⟨0,h0⟩) (fun _ hz => (sub hz).2)
    have l := le_csSup (bddAbove_Icc.mono sub) h0
    left
    exact (Real.le_sqrt l hp).mp u
  · right
    have eq : {d | Watch C x 0 i d} = ∅ := Set.eq_empty_of_forall_notMem (fun d h => w ⟨d,h⟩)
    simp [observed,eq]

lemma price {d u : ℝ} (hu : 0 ≤ u) (h : d^2 ≤ 4*(1-u)*u ∨ d=0) :
    1-√(1-d^2) ≤ 2*u := by
  rcases h with h|rfl
  · have k : (1-2*u)^2 ≤ 1-d^2 := by nlinarith
    linarith only [Real.le_sqrt_of_sq_le k]
  · simp; linarith

theorem accumulated (C : Circuit D H n) (x : H) (hx : ‖x‖=1) :
    1 + D.t/D.r*(∑ i ∈ range n, (1-√(1-(C.observed x i)^2))) ≤ C.error x 0 / 2 / optimum D n := by
  have g := sum_le_sum (s:=range n) (fun i _ => price (C.pos x 0 i) (C.observed_sq x hx i))
  rw [← mul_sum] at g
  have op : 0 < optimum D n := half_pos (sheet D n).pos
  rw [le_div_iff₀ op]
  refine le_trans ?_ (C.defect_bound x hx)
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_left _ op.le
  apply add_le_add le_rfl
  exact (mul_le_mul_of_nonneg_left g (div_nonneg D.ht.le D.hr.le)).trans_eq (by ring)

theorem all_records {C : Circuit D H n} {x : H} (hx : ‖x‖=1)
    (he : C.error x 0 / 2 = optimum D n) {i : ℕ} (hi : i < n) {d : ℝ} (w : Watch C x 0 i d) : d=0 := by
  have h := w.cone.sq
  rw [C.optimal_zero x hx he hi,mul_zero] at h
  exact sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _))

end Circuit
end Quantum.Spin

end
