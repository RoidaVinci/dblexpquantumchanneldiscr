import Quantum.Spin.Records.Observers

/-! # The best readout after a final sign flip -/

noncomputable section
open Real Set Finset
namespace Quantum.Spin.Circuit
variable {H G K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {D : Optics} {n : ℕ}

def fail (M : G →ₗᵢ[ℂ] Double K) (p : Bool) (x : G) :=
  if p then ‖(M x).snd‖^2 else ‖(M x).fst‖^2

lemma fail_sum (M : G →ₗᵢ[ℂ] Double K) (x : G) : fail M true x + fail M false x = ‖x‖^2 := by
  rw [← M.norm_map x,WithLp.prod_norm_sq_eq_of_L2];simp [fail,add_comm]

def cost (D : Optics) (T : Prep H G) (V : Bool → Bool → G →ₗᵢ[ℂ] Double K) (x y : H) (flip : Bool) :=
  ∑ l : Bool, ∑ j : Bool, (fail (V l (if flip then !j else j)) true (row D T true l j (x+y)) +
    fail (V l (if flip then !j else j)) false (row D T false l j (x-y)))

lemma cost_swap (D : Optics) (T : Prep H G) (V : Bool → Bool → G →ₗᵢ[ℂ] Double K) (x y : H)
    (h : T.loss x y = 0) : cost D T V x y false + cost D T V x y true = 2*(‖x‖^2+‖y‖^2) := by
  rw [← (masses h).2,← row_mass D T false (x-y),cost,cost,← sum_add_distrib,mul_sum]
  apply sum_congr rfl;intro l _
  simp only [Fintype.sum_bool,sign_swap h D,Bool.not_true,Bool.not_false,if_true,Bool.false_eq_true,if_false]
  linarith only [fail_sum (V l true) (row D T false l true (x-y)),
    fail_sum (V l false) (row D T false l true (x-y)),fail_sum (V l true) (row D T false l false (x-y)),
    fail_sum (V l false) (row D T false l false (x-y))]

/-- The decoder sees the whole surviving reference and the reported sign.
Use the same decoder in the two branches of the independent flip. -/
inductive Last {D : Optics} : {H : Type} → [NormedAddCommGroup H] → [InnerProductSpace ℂ H] →
    {n : ℕ} → Circuit D H n → H → H → ℝ → ℝ → Prop
  | here {H G K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [NormedAddCommGroup G] [InnerProductSpace ℂ G] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
      {T : Prep H G} {L R : Circuit D (Double G) 0} {x y : H}
      (V : Bool → Bool → Double G →ₗᵢ[ℂ] Double K) :
      Last (.call T L R) x y (cost D (tagProbe T) V x y false) (cost D (tagProbe T) V x y true)
  | later {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [NormedAddCommGroup G] [InnerProductSpace ℂ G] {n : ℕ} {T : Prep H G}
      {L R : Circuit D (Double G) (n+1)} {x y : H} {a b c d : ℝ}
      (left : Last L (T.A D x) (T.A D y) a b)
      (right : Last R (T.B D x y) (T.B D y x) c d) : Last (.call T L R) x y (a+c) (b+d)

theorem Last.swap {C : Circuit D H n} {x y : H} {a b : ℝ} (h : Last C x y a b)
    (z : C.defect x y (n-1) = 0) : a+b = 2*(‖x‖^2+‖y‖^2) := by
  induction h with
  | @here H G K _ _ _ _ _ _ T L R x y V =>
    apply cost_swap
    change T.loss x y = 0 at z
    simpa [Prep.loss,tagProbe,injectFirst] using z
  | @later H G _ _ _ _ n T L R x y a b c d h k ih jh =>
    simp only [Nat.add_sub_cancel,defect] at z ih jh
    have u := L.pos (T.A D x) (T.A D y) n
    have v := R.pos (T.B D x y) (T.B D y x) n
    rw [← T.conserve D x y]
    linarith only [ih (by linarith),jh (by linarith)]

def intact (C : Circuit D H n) (x : H) := {r : ℝ | ∃ a b, Last C x 0 a b ∧ r=a/2}
def noisy (C : Circuit D H n) (x : H) (p : ℝ) := {r : ℝ | ∃ a b, Last C x 0 a b ∧ r=((1-p)*a+p*b)/2}

theorem flip_set (C : Circuit D H (n+1)) (x : H) (hx : ‖x‖=1)
    (he : C.error x 0 / 2 = optimum D (n+1)) (p : ℝ) :
    noisy C x p = (fun a => (1-p)*a+p*(1-a)) '' intact C x := by
  have z := C.optimal_zero x hx he (Nat.lt_succ_self n)
  have e (a b : ℝ) (h : Last C x 0 a b) : ((1-p)*a+p*b)/2 = (1-p)*(a/2)+p*(1-a/2) := by
    have k := h.swap z
    simp only [hx,one_pow,norm_zero,zero_pow (by decide : 2 ≠ 0),add_zero] at k
    linear_combination p/2*k
  ext r;constructor
  · rintro ⟨a,b,h,rfl⟩;exact ⟨_,⟨a,b,h,rfl⟩,(e a b h).symm⟩
  · rintro ⟨_,⟨a,b,h,rfl⟩,rfl⟩;exact ⟨a,b,h,(e a b h).symm⟩

def wire (l j : Bool) : Double G →ₗᵢ[ℂ] Double G where
  toFun x := if l then both x.fst (sgn j x.snd) else both x.snd (sgn j x.fst)
  map_add' := by
    intros;apply WithLp.ofLp_injective 2;cases l <;> cases j <;> simp [sgn,both,add_comm]
  map_smul' := by
    intros;apply WithLp.ofLp_injective 2;cases l <;> cases j <;> simp [sgn,both]
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2 x]
    cases l <;> cases j <;> simp [sgn,add_comm]

lemma raw_wire (D : Optics) (T : Prep H G) (p l j : Bool) (x : H) :
    row D (tagProbe T) p l j x = phase p l (amp (1/2) (wire l j (letter D T p l x))) := by
  cases l <;> cases p <;> cases j <;> apply WithLp.ofLp_injective 2 <;>
    simp [row,tagProbe,wire,phase,letter,Prep.A,sgn,amp,both,injectFirst]

lemma raw_fail (D : Optics) (T : Prep H G) (p l j : Bool) (x : H) (V : Double G →ₗᵢ[ℂ] Double K) :
    fail V p (row D (tagProbe T) p l j x) = (1/2)*fail (V.comp (wire l j)) p (letter D T p l x) := by
  rw [raw_wire]
  cases p <;> cases l <;> simp [fail,phase,sgn,amp,norm_smul,mul_pow,sq_abs,Real.sq_sqrt]

def readSign (D : Optics) (T : Prep H G) (V : Bool → Bool → Double G →ₗᵢ[ℂ] Double K) (j : Bool) :=
  Circuit.call (D:=D) T (.read ((V true j).comp (wire true j))) (.read ((V false j).comp (wire false j)))

lemma cost_intact (D : Optics) (T : Prep H G) (V : Bool → Bool → Double G →ₗᵢ[ℂ] Double K) (x y : H) :
    cost D (tagProbe T) V x y false = ((readSign D T V true).error x y + (readSign D T V false).error x y)/2 := by
  simp only [cost,Fintype.sum_bool,Bool.false_eq_true,if_false,raw_fail]
  simp only [separate,readSign,wrong,letter,fail,if_true,Bool.false_eq_true,if_false]
  ring

theorem Last.better {C : Circuit D H n} {x y : H} {a b : ℝ} (h : Last C x y a b) :
    ∃ C' : Circuit D H n, C'.error x y ≤ a := by
  induction h with
  | @here H G K _ _ _ _ _ _ T L R x y V =>
    rw [cost_intact]
    rcases le_total ((readSign D T V true).error x y) ((readSign D T V false).error x y) with e|e
    · exact ⟨readSign D T V true,by linarith only [e]⟩
    · exact ⟨readSign D T V false,by linarith only [e]⟩
  | @later H G _ _ _ _ n T L R x y a b c d h k ih jh =>
    obtain ⟨A,u⟩ := ih;obtain ⟨B,v⟩ := jh
    exact ⟨.call T A B,add_le_add u v⟩

def undo (l j : Bool) : Double G →ₗᵢ[ℂ] Double G where
  toFun := correct l j
  map_add' := by
    intros;apply WithLp.ofLp_injective 2;cases l <;> cases j <;> simp [correct,sgn,both,add_comm]
  map_smul' := by
    intros;apply WithLp.ofLp_injective 2;cases l <;> cases j <;> simp [correct,sgn,both]
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2 x]
    cases l <;> cases j <;> simp [correct,sgn,add_comm]

lemma undo_wire (l j : Bool) (z : Double G) : undo l j (wire l j z) = z := by
  apply WithLp.ofLp_injective 2
  cases l <;> cases j <;> simp [undo,wire,correct,sgn,both] <;> rfl

def padL : H →ₗᵢ[ℂ] WithLp 2 (H × K) where
  toFun x := WithLp.toLp 2 (x,0)
  map_add' := by intros;apply WithLp.ofLp_injective 2;simp
  map_smul' := by intros;apply WithLp.ofLp_injective 2;simp
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2];simp

def padR : K →ₗᵢ[ℂ] WithLp 2 (H × K) where
  toFun x := WithLp.toLp 2 (0,x)
  map_add' := by intros;apply WithLp.ofLp_injective 2;simp
  map_smul' := by intros;apply WithLp.ofLp_injective 2;simp
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2];simp

def pad (i : G →ₗᵢ[ℂ] K) (M : H →ₗᵢ[ℂ] Double G) : H →ₗᵢ[ℂ] Double K where
  toFun z := both (i (M z).fst) (i (M z).snd)
  map_add' := by intros;apply WithLp.ofLp_injective 2;simp [both]
  map_smul' := by intros;apply WithLp.ofLp_injective 2;simp [both]
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖both (i (M x).fst) (i (M x).snd)‖^2 = ‖x‖^2
    rw [both_norm,i.norm_map,i.norm_map,← WithLp.prod_norm_sq_eq_of_L2 (M x),M.norm_map]

lemma pad_error (i : G →ₗᵢ[ℂ] K) (M : H →ₗᵢ[ℂ] Double G) (x y : H) :
    readError (pad i M) x y = readError M x y := by
  change ‖i (M (x+y)).snd‖^2+‖i (M (x-y)).fst‖^2 = _
  rw [i.norm_map,i.norm_map];rfl

theorem Last.achieve (C : Circuit D H (n+1)) (x y : H) : ∃ b, Last C x y (C.error x y) b := by
  induction n generalizing H with
  | zero =>
    cases C with
    | @call _ _ G _ _ _ _ T L R =>
      cases L with
      | @read _ J _ _ _ _ A =>
        cases R with
        | @read _ K _ _ _ _ B =>
          let V (l j : Bool) : Double G →ₗᵢ[ℂ] Double (WithLp 2 (J × K)) :=
            (if l then pad padL A else pad padR B).comp (undo l j)
          have f (l j : Bool) : (V l j).comp (wire l j) =
              (if l then pad (padL (K:=K)) A else pad (padR (H:=J)) B) := by
            ext z : 1
            exact congrArg (fun u => (if l then pad (padL (K:=K)) A else
              pad (padR (H:=J)) B) u) (undo_wire l j z)
          have h : cost D (tagProbe T) V x y false = (call T (.read A) (.read B) (D:=D)).error x y := by
            rw [cost_intact]
            simp only [readSign,f,if_true,Bool.false_eq_true,if_false,error,pad_error]
            ring
          rw [← h]
          exact ⟨_,.here V⟩
  | succ n ih =>
    cases C with
    | call T L R =>
      obtain ⟨_,h⟩ := ih L (T.A D x) (T.A D y)
      obtain ⟨_,k⟩ := ih R (T.B D x y) (T.B D y x)
      exact ⟨_,.later h k⟩

theorem sign_noise (C : Circuit D H (n+1)) (x : H) (hx : ‖x‖ = 1)
    (he : C.error x 0 / 2 = optimum D (n+1)) {p : ℝ} (hp : p ∈ Icc (0:ℝ) (1/2)) :
    IsLeast (noisy C x p) (p+(1-2*p)*optimum D (n+1)) := by
  rw [flip_set C x hx he p]
  apply unannounced _ hp
  obtain ⟨b,h⟩ := Last.achieve C x 0
  refine ⟨⟨_,b,h,he.symm⟩,?_⟩
  rintro _ ⟨a,b,k,rfl⟩
  obtain ⟨A,u⟩ := k.better
  exact ((one_qubit_optimum D (n+1)).2 A x hx).trans (by gcongr)

end Quantum.Spin.Circuit
