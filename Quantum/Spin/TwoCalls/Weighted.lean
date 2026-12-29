import Quantum.Spin.TwoCalls.Erasure
import Quantum.Spin.TwoCalls.Printout

/-! # The two-call frontier at arbitrary positive weights

In Appendix B.5 the three x-coordinates are Point.c, b, a. The corresponding
y-coordinates are u, v, w. Only the normalization and final bias depend on
the detector. The two signs in an X readout still have equal weight.
-/

noncomputable section
open Real Set
open scoped InnerProductSpace
namespace Quantum.Spin.Weighted

variable (D : Optics)
variable {H G K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [NormedAddCommGroup K] [InnerProductSpace ℂ K]

def z (P : Point) := (P.u + P.v + P.w) / D.t

def valid (P : Point) : Prop :=
  0 ≤ P.c ∧ 0 ≤ P.b ∧ 0 ≤ P.a ∧ 0 ≤ P.u ∧ 0 ≤ P.v ∧ 0 ≤ P.w ∧
  P.c + P.b + P.a + z D P = 1

/-- The two possible last letters after the first disagreement. -/
def finish (P : Point) :=
  gain (D.r * P.c + P.a) (D.r * P.u + P.w) +
  gain (P.b + D.t * P.u) (P.v + D.t * P.c)

/-- Equation (B9). The first term comes from initial agreement. -/
def score (P : Point) := D.r * z D P * √D.t + finish D P

lemma total_y (P : Point) : P.u + P.v + P.w = D.t * z D P :=
  (mul_div_cancel₀ _ D.ht.ne').symm

lemma half_gain {s : ℝ} (hs : 0 ≤ s) :
    gain (s/2) (D.t * (s/2)) = s * √D.t := by
  apply (sq_eq_sq₀ (gain_nonneg _ _) (by positivity)).mp
  rw [gain_sq (by positivity) (mul_nonneg D.ht.le (by positivity)),
    mul_pow, Real.sq_sqrt D.ht.le]
  ring

/-! ## Upper bound on the attainable bias -/

lemma last_bound (C : Circuit D H 0) (x y : H) :
    ‖x‖^2 + ‖y‖^2 - C.error x y ≤ gain (‖x‖^2) (‖y‖^2) := by
  cases C with
  | read M => exact final_bias (.read M) x y

lemma pair_bound (T : Prep H G) (L R : Circuit D (Double G) 0) (x y : H) :
    ‖x‖^2 + ‖y‖^2 - (Circuit.call T L R).error x y ≤ finish D (weights T x y) := by
  have a := last_bound D L (T.A D x) (T.A D y)
  have b := last_bound D R (T.B D x y) (T.B D y x)
  rw [← T.conserve D x y, Circuit.error]
  have h := add_le_add a b
  rw [← add_sub_add_comm] at h
  simpa only [Prep.A_sq, Prep.B_sq, finish, weights] using h

lemma one_bound (C : Circuit D H 1) (x : H) :
    ‖x‖^2 - C.error x 0 ≤ ‖x‖^2 * √D.t := by
  cases C with
  | call T L R =>
    have h := pair_bound D T L R x 0
    simp only [weights, finish, map_zero, norm_zero, zero_pow (by decide : 2 ≠ 0),
      add_zero, zero_add, gain, mul_zero, Real.sqrt_zero] at h
    refine h.trans ?_
    apply gain_le (by positivity)
    rw [mul_pow, Real.sq_sqrt D.ht.le]
    have u : ‖T.b x‖^2 + ‖T.c x‖^2 ≤ ‖x‖^2 :=
      by linarith only [T.mass x, sq_nonneg ‖T.a x‖]
    have e : 4 * (‖T.b x‖^2 * ‖T.c x‖^2) ≤ (‖x‖^2)^2 :=
      by nlinarith only [pow_le_pow_left₀ (by positivity) u 2,
        sq_nonneg (‖T.b x‖^2 - ‖T.c x‖^2)]
    linarith only [mul_le_mul_of_nonneg_right e D.ht.le]

/-- Transfer unused first-probe weight to b. The last B branch gains at
least w √t, paying for the entire decrease on the first A branch. -/
lemma shift_bound (U : Prep H G) (x y : H) {w : ℝ} (hw : 0 ≤ w) :
    let P := weights U x y
    P.early ≤ (shifted P w).early ∧
    (D.r * z D P + w) * √D.t + finish D P ≤ score D (shifted P w) := by
  let P := weights U x y
  have a : 0 ≤ P.a := sq_nonneg _
  have b : 0 ≤ P.b := sq_nonneg _
  have c : 0 ≤ P.c := sq_nonneg _
  have u : 0 ≤ P.u := sq_nonneg _
  have v : 0 ≤ P.v := sq_nonneg _
  have k : 0 ≤ P.w := sq_nonneg _
  have hr := D.hr
  have ht := D.ht
  have w2 : 0 ≤ w/2 := by positivity
  refine ⟨add_le_add (add_le_add (gain_mono c u (le_add_of_nonneg_right w2) le_rfl)
    (gain_mono b v (le_add_of_nonneg_right w2) le_rfl)) le_rfl, ?_⟩
  have A := gain_mono (a := D.r * P.c + P.a) (b := D.r * P.u + P.w)
    (c := D.r * (P.c + w/2) + P.a) (by positivity) (by positivity)
    (add_le_add_left (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right w2) hr.le) _) le_rfl
  have B := gain_add (a := P.b + D.t * P.u) (b := P.v + D.t * P.c)
    (by positivity) (by positivity) w2 (mul_nonneg ht.le w2)
  rw [half_gain D hw] at B
  change (D.r * z D P + w) * √D.t + finish D P ≤ score D (shifted P w)
  simp only [score, finish, shifted]
  rw [show P.b + w/2 + D.t * P.u = P.b + D.t * P.u + w/2 by ring,
    show P.v + D.t * (P.c + w/2) = P.v + D.t * P.c + D.t * (w/2) by ring]
  change _ ≤ D.r * z D P * √D.t + _
  linarith only [A, B]

theorem reduction (T : Prep H G) (A : Circuit D (Double G) 1)
    (U : Prep (Double G) K) (L R : Circuit D (Double K) 0) (x : H) (hx : ‖x‖ = 1)
    {d : ℝ} (w : BackupTest U (T.B D x 0) (T.B D 0 x) d) :
    ∃ P : Point, valid D P ∧ d ≤ P.early ∧
      (1 - score D P)/2 ≤ (Circuit.call T A (.call U L R)).error x 0 / 2 := by
  let X := T.B D x 0
  let Y := T.B D 0 x
  let P := weights U X Y
  have ez : z D P = ‖T.c x‖^2 := by
    change (‖U.c Y‖^2 + ‖U.b Y‖^2 + ‖U.a Y‖^2) / D.t = _
    rw [U.mass, show ‖Y‖^2 = _ from T.B_sq D 0 x]
    simp [D.ht.ne']
  have ep : P.c + P.b + P.a = ‖T.b x‖^2 := by
    change ‖U.c X‖^2 + ‖U.b X‖^2 + ‖U.a X‖^2 = _
    rw [U.mass, show ‖X‖^2 = _ from T.B_sq D x 0]
    simp
  obtain ⟨g, h⟩ := shift_bound D U X Y (sq_nonneg ‖T.a x‖)
  refine ⟨shifted P (‖T.a x‖^2), ?_, w.bound.trans g, ?_⟩
  · have s := T.mass x
    rw [hx,one_pow] at s
    refine ⟨add_nonneg (sq_nonneg _) (by positivity), add_nonneg (sq_nonneg _) (by positivity),
      sq_nonneg _, sq_nonneg _, sq_nonneg _, sq_nonneg _, ?_⟩
    change P.c + ‖T.a x‖^2/2 + (P.b + ‖T.a x‖^2/2) + P.a + z D P = 1
    linarith only [ep, ez, s]
  · have u := one_bound D A (T.A D x)
    have v := pair_bound D U L R X Y
    have m := T.conserve D x 0
    have eq : T.A D 0 = 0 := by apply WithLp.ofLp_injective 2; simp [Prep.A, amp, both]
    simp only [eq, hx, one_pow, norm_zero, zero_pow (by decide : 2 ≠ 0)] at m
    have e : ‖T.A D x‖^2 = D.r * z D P + ‖T.a x‖^2 := by rw [ez, T.A_sq]
    rw [← e] at h
    rw [Circuit.error, eq]
    dsimp only [P, X, Y] at *
    linarith only [m, u, v, h]

/-! ## Simultaneous attainment -/

lemma end_read [FiniteDimensional ℂ H] (x y : H) (h : ⟪x,y⟫_ℂ = ⟪y,x⟫_ℂ) :
    ∃ M : Circuit D H 0, ‖x‖^2 + ‖y‖^2 - M.error x y = gain (‖x‖^2) (‖y‖^2) := by
  obtain ⟨M,hM⟩ := read_real x y h
  exact ⟨.read M,(bias_eq M x y).symm.trans hM⟩

/-- Orthogonal tags realize both triples of weights even for a zero input branch. -/
theorem prepare {P : Point} (h : valid D P) :
    ∃ T : Prep Bit Bit,
    let x := front (1-z D P)
    let y := back (D.t * z D P)
    T.c x = front P.c ∧ T.b x = front P.b ∧ T.a x = front P.a ∧
    T.c y = back P.u ∧ T.b y = back P.v ∧ T.a y = back P.w := by
  obtain ⟨hc,hb,ha,hu,hv,hw,eq⟩ := h
  obtain ⟨a,b,c,h₁,i,j,k⟩ := normalize3 hc hb ha (show P.c+P.b+P.a=1-z D P by linarith)
  obtain ⟨u,v,w,h₂,l,m,n⟩ := normalize3 hu hv hw (show P.u+P.v+P.w=D.t * z D P from total_y D P)
  exact ⟨tag a b c u v w h₁ h₂,diag_front _ i,diag_front _ j,diag_front _ k,
    diag_back _ l,diag_back _ m,diag_back _ n⟩

theorem last_pair (P : Point) (ok : valid D P) :
    ∃ (T : Prep Bit Bit) (L R : Circuit D (Double Bit) 0),
    let x := front (1-z D P)
    let y := back (D.t * z D P)
    P.early = outside T Xbasis x y ∧
    1-z D P+D.t * z D P-(Circuit.call T L R).error x y = finish D P := by
  obtain ⟨T,h⟩ := prepare D ok
  let x := front (1-z D P)
  let y := back (D.t * z D P)
  obtain ⟨c,b,a,u,v,w⟩ := h
  obtain ⟨hc,hb,ha,hu,hv,hw,eq⟩ := ok
  have hx : 0 ≤ 1-z D P := by linarith
  have hy : 0 ≤ D.t * z D P := by rw [← total_y]; positivity
  have A : ⟪T.A D x,T.A D y⟫_ℂ = ⟪T.A D y,T.A D x⟫_ℂ := by
    simp only [Prep.A,x,y,c,a,u,w,both_inner,amp,inner_smul_left,inner_smul_right,orth,orth',mul_zero]
  have B : ⟪T.B D x y,T.B D y x⟫_ℂ = ⟪T.B D y x,T.B D x y⟫_ℂ := by
    simp only [Prep.B,x,y,c,b,u,v,both_inner,amp,inner_smul_left,inner_smul_right,orth,orth',mul_zero]
  obtain ⟨L,hL⟩ := end_read D _ _ A
  obtain ⟨R,hR⟩ := end_read D _ _ B
  refine ⟨T,L,R,?_,?_⟩
  · rw [outside,c,b,a,u,v,w,Xgain hc hu,Xgain hb hv,Xgain ha hw];rfl
  · have g := T.conserve D x y
    rw [show ‖x‖^2 = _ from front_sq hx,show ‖y‖^2 = _ from back_sq hy] at g
    change _ - (Circuit.call T L R).error x y = _
    rw [Circuit.error,← g,add_sub_add_comm,hL,hR,T.A_sq,T.A_sq,T.B_sq,T.B_sq]
    simp only [x,y,c,b,a,u,v,w,front_sq hc,front_sq hb,front_sq ha,back_sq hu,back_sq hv,back_sq hw,
      finish]

lemma terminal {p m : ℝ} (hp : 0 ≤ p) (hm : 0 ≤ m) :
    Play D 0 p m (p + m - gain p m) := by
  convert Play.read hp hm using 1
  rw [gain, Real.sqrt_mul hp]
  nlinarith only [Real.sq_sqrt hp, Real.sq_sqrt hm]

lemma best_single {s : ℝ} (hs : 0 ≤ s) : Play D 1 s 0 (s - s * √D.t) := by
  have h : 0 ≤ s/2 := by positivity
  have A := terminal D (mul_nonneg D.hr.le h) (le_refl 0)
  have B := terminal D h (mul_nonneg D.ht.le h)
  convert Play.step h h le_rfl (by ring : s/2 + s/2 = s) A B using 1
  rw [half_gain D hs, show gain (D.r * (s/2)) 0 = 0 by simp [gain]]
  linarith only [congrArg (· * s) D.total]

theorem attain (P : Point) (ok : valid D P) :
    ∃ (T : Prep Bit ℂ) (A : Circuit D Bit 1) (U : Prep Bit Bit)
      (L R : Circuit D (Double Bit) 0),
    P.early = outside U Xbasis (T.B D (front 1) 0) (T.B D 0 (front 1)) ∧
    (Circuit.call T A (.call U L R)).error (front 1) 0 / 2 = (1 - score D P)/2 := by
  obtain ⟨U,L,R,h,k⟩ := last_pair D P ok
  obtain ⟨hc,hb,ha,hu,hv,hw,eq⟩ := ok
  have hz : 0 ≤ z D P := div_nonneg (by positivity) D.ht.le
  have hx : 0 ≤ 1 - z D P := by linarith
  let T := encoder (√(z D P)) (√(1 - z D P)) (by rw [Real.sq_sqrt hz, Real.sq_sqrt hx]; ring)
  have ta : T.A D (front 1) = front (D.r * z D P) := by
    simp [T, encoder, Prep.A, amp, front, both, Real.sqrt_mul D.hr.le]
    rfl
  have tz : T.A D 0 = 0 := by apply WithLp.ofLp_injective 2; simp [Prep.A, amp, both]
  have tb : T.B D (front 1) 0 = front (1 - z D P) := by simp [T,encoder,Prep.B,amp,front,both]
  have td : T.B D 0 (front 1) = back (D.t * z D P) := by
    simp [T, encoder, Prep.B, amp, front, back, both, Real.sqrt_mul D.ht.le]
  obtain ⟨A,g⟩ := (best_single D (mul_nonneg D.hr.le hz)).circuit
  rw [show back 0 = 0 by apply WithLp.ofLp_injective 2; simp [back,both]] at g
  refine ⟨T,A,U,L,R,by rwa [tb,td],?_⟩
  rw [Circuit.error, ta, tz, tb, td, g, score]
  linarith only [k, congrArg (· * z D P) D.total]

/-! ## The optimization in B.5 and recovery in B.6 -/

/-- Give the observer one common measurement on the outside register. -/
def Accessible (d p : ℝ) := ∃ (H G K J : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (_ : NormedAddCommGroup G) (_ : InnerProductSpace ℂ G) (_ : NormedAddCommGroup K)
    (_ : InnerProductSpace ℂ K) (_ : NormedAddCommGroup J) (_ : InnerProductSpace ℂ J)
    (T : Prep H G) (A : Circuit D (Double G) 1) (U : Prep (Double G) K)
    (L R : Circuit D (Double K) 0) (x : H) (M : K →ₗᵢ[ℂ] Double J),
    ‖x‖ = 1 ∧ d ≤ outside U M (T.B D x 0) (T.B D 0 x) ∧
    (Circuit.call T A (.call U L R)).error x 0 / 2 ≤ p

/-- The observer may use the last letter after erasure of the last sign. -/
def Erased (d p : ℝ) := ∃ (H G K J : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (_ : NormedAddCommGroup G) (_ : InnerProductSpace ℂ G) (_ : NormedAddCommGroup K)
    (_ : InnerProductSpace ℂ K) (_ : NormedAddCommGroup J) (_ : InnerProductSpace ℂ J)
    (T : Prep H G) (A : Circuit D (Double G) 1) (U : Prep (Double G) K)
    (L R : Circuit D (Double K) 0) (x : H) (V : Bool → K →ₗᵢ[ℂ] Double J),
    ‖x‖ = 1 ∧ d ≤ erased D U V (T.B D x 0) (T.B D 0 x) ∧
    (Circuit.call T A (.call U L R)).error x 0 / 2 ≤ p

theorem accessible_erased {d p : ℝ} (h : Accessible D d p) : Erased D d p := by
  obtain ⟨H,G,K,J,_,_,_,_,_,_,_,_,T,A,U,L,R,x,M,hx,hd,he⟩ := h
  refine ⟨H,G,K,J,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,inferInstance,T,A,U,L,R,x,fun _ => M,hx,?_,he⟩
  rwa [no_letter_needed]

theorem erased_bound_point {d p : ℝ} (h : Erased D d p) :
    ∃ P : Point, valid D P ∧ d ≤ P.early ∧ (1 - score D P)/2 ≤ p := by
  obtain ⟨H,G,K,J,_,_,_,_,_,_,_,_,T,A,U,L,R,x,V,hx,hd,he⟩ := h
  obtain ⟨b,w,e⟩ := erased_bound D U V (T.B D x 0) (T.B D 0 x)
  obtain ⟨P,hP,g,l⟩ := reduction D T A U L R x hx w
  exact ⟨P,hP,hd.trans (e.trans g),l.trans he⟩

theorem frontier (d p : ℝ) : Accessible D d p ↔
    ∃ P : Point, valid D P ∧ d ≤ P.early ∧ (1 - score D P)/2 ≤ p := by
  refine ⟨fun h => erased_bound_point D (accessible_erased D h), ?_⟩
  rintro ⟨P,h,g,l⟩
  obtain ⟨T,A,U,L,R,w,e⟩ := attain D P h
  refine ⟨Bit,ℂ,Bit,ℂ,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,T,A,U,L,R,front 1,Xbasis,by simp [front,both],?_,e.trans_le l⟩
  rwa [← w]

theorem recovery (d p : ℝ) : Erased D d p ↔ Accessible D d p :=
  ⟨fun h => (frontier D d p).mpr (erased_bound_point D h), accessible_erased D⟩

/-- The plotted specialization agrees with the original balanced theorem.
Even a different allowed measurement on each hidden level gives the same region. -/
theorem figure_two (d p : ℝ) : Accessible balanced d p ↔ Feasible d p := by
  rw [← recovery]
  exact erasure_frontier _ _

/-! ## A written backup before the last call -/

open Written

def leftX (P : Point) := both (amp D.r (first P.c)) (first P.a)
def leftY (P : Point) (j : Bool) := both (amp D.r (second j P.u)) (second j P.w)
def rightX (P : Point) (j : Bool) := both (first P.b) (amp D.t (second j P.u))
def rightY (P : Point) (j : Bool) := both (second j P.v) (amp D.t (first P.c))

lemma real_pair (P : Point) (j : Bool) :
    ⟪leftX D P,leftY D P j⟫_ℂ = ⟪leftY D P j,leftX D P⟫_ℂ ∧
    ⟪rightX D P j,rightY D P j⟫_ℂ = ⟪rightY D P j,rightX D P j⟫_ℂ := by
  simp only [leftX,leftY,rightX,rightY,both_inner]
  cases j <;> simp [first,second,sgn,amp,RCLike.inner_apply] <;> constructor <;> ring

def recordBias (P : Point) (j : Bool) (L R : Bit →ₗᵢ[ℂ] Double Bit) :=
  bias L (leftX D P) (leftY D P j) + bias R (rightX D P j) (rightY D P j)

lemma conditional (P : Point) (ok : valid D P) (j : Bool) :
    ∃ L R, recordBias D P j L R = finish D P/2 := by
  obtain ⟨hc,hb,ha,hu,hv,hw,_⟩ := ok
  obtain ⟨L,l⟩ := read_real _ _ (real_pair D P j).1
  obtain ⟨R,r⟩ := read_real _ _ (real_pair D P j).2
  refine ⟨L,R,?_⟩
  rw [recordBias,l,r,leftX,leftY,rightX,rightY,both_norm,both_norm,both_norm,both_norm]
  simp only [amp_sq D.hr.le,amp_sq D.ht.le,Written.first_sq hc,Written.first_sq ha,Written.first_sq hb,
    second_sq j hu,second_sq j hw,second_sq j hv]
  rw [show D.r * (P.c/2)+P.a/2 = (D.r * P.c + P.a)/2 by ring,
      show D.r * (P.u/2)+P.w/2 = (D.r * P.u + P.w)/2 by ring,
      show P.b/2+D.t*(P.u/2) = (P.b+D.t*P.u)/2 by ring,
      show P.v/2+D.t*(P.c/2) = (P.v+D.t*P.c)/2 by ring,gain_half,gain_half,finish]
  ring

theorem simultaneous (P : Point) (h : valid D P) :
    ∃ (T : Prep Bit Bit) (L R : Bool → Bit →ₗᵢ[ℂ] Double Bit),
    let x := front (1-z D P)
    let y := back (D.t * z D P)
    bias Xbasis (T.c x) (T.c y)+bias Xbasis (T.b x) (T.b y)+bias Xbasis (T.a x) (T.a y) = P.early ∧
    (∀ j, both (amp D.r (select j (T.c x))) (select j (T.a x)) = leftX D P ∧
      both (amp D.r (select j (T.c y))) (select j (T.a y)) = leftY D P j ∧
      both (select j (T.b x)) (amp D.t (select j (T.c y))) = rightX D P j ∧
      both (select j (T.b y)) (amp D.t (select j (T.c x))) = rightY D P j) ∧
    (∑ j, recordBias D P j (L j) (R j)) = finish D P := by
  obtain ⟨T,c,b,a,u,v,w⟩ := prepare D h
  choose L R eq using conditional D P h
  obtain ⟨hc,hb,ha,hu,hv,hw,_⟩ := h
  refine ⟨T,L,R,?_,?_,?_⟩
  · rw [c,b,a,u,v,w,Xgain hc hu,Xgain hb hv,Xgain ha hw];rfl
  · intro j
    rw [c,b,a,u,v,w,(selected P.c P.u j).1,(selected P.c P.u j).2,
      (selected P.b P.v j).1,(selected P.b P.v j).2,(selected P.a P.w j).1,(selected P.a P.w j).2]
    exact ⟨rfl,rfl,rfl,rfl⟩
  · rw [Fintype.sum_bool,eq,eq];ring

/-! ## The maximum and the domain of the curve -/

lemma endpoint (P : Point) (ok : valid D P) : P.early ≤ √D.t := by
  obtain ⟨hc,hb,ha,hu,hv,hw,eq⟩ := ok
  have e := gain_add (add_nonneg hc hb) (add_nonneg hu hv) ha hw
  have k := (add_le_add_left (gain_add hc hu hb hv) (gain P.a P.w)).trans e
  rw [total_y D P, show P.c + P.b + P.a = 1 - z D P by linarith] at k
  refine k.trans (gain_le (by positivity) ?_)
  rw [Real.sq_sqrt D.ht.le]
  linarith only [mul_nonneg D.ht.le (sq_nonneg (2 * z D P - 1))]

lemma full_backup : ∃ P : Point, valid D P ∧ P.early = √D.t := by
  let P : Point := ⟨1/2, 0, 0, D.t * (1/2), 0, 0⟩
  have ht := D.ht
  have hz : z D P = 1/2 := by simp [z, P, ht.ne']
  refine ⟨P, ⟨by norm_num [P], le_rfl, le_rfl, by dsimp [P]; positivity, le_rfl, le_rfl, ?_⟩, ?_⟩
  · rw [hz]
    norm_num [P]
  · change gain (1/2) (D.t * (1/2)) + gain 0 0 + gain 0 0 = _
    rw [half_gain D zero_le_one]
    simp [gain]

private def unpack (x : Fin 6 → ℝ) : Point := ⟨x 0, x 1, x 2, x 3, x 4, x 5⟩

private def mass (x : Fin 6 → ℝ) := x 0 + x 1 + x 2 + z D (unpack x)

private lemma coords (P : Point) (ok : valid D P) :
    ∃ x ∈ Icc (0 : Fin 6 → ℝ) 1, unpack x = P := by
  obtain ⟨hc,hb,ha,hu,hv,hw,eq⟩ := ok
  have hz : 0 ≤ z D P := div_nonneg (by positivity) D.ht.le
  have yh : P.u + P.v + P.w ≤ z D P := by
    rw [total_y D P]
    exact mul_le_of_le_one_left hz (by linarith [D.hr, D.total])
  refine ⟨![P.c,P.b,P.a,P.u,P.v,P.w], ⟨?_, ?_⟩, rfl⟩
  · intro i
    fin_cases i <;> simp <;> linarith
  · intro i
    fin_cases i <;> simp <;> linarith

/-- The feasible set is closed in the unit cube. A full backup supplies a
point for every allowed d, including the right endpoint. -/
theorem maximum {d : ℝ} (hd : d ≤ √D.t) :
    ∃ P : Point, valid D P ∧ d ≤ P.early ∧
      ∀ Q : Point, valid D Q → d ≤ Q.early → score D Q ≤ score D P := by
  let S := Icc (0 : Fin 6 → ℝ) 1 ∩
    ({x | mass D x = 1} ∩ {x | d ≤ (unpack x).early})
  have cm : Continuous (mass D) := by unfold mass; simp only [z, unpack]; fun_prop
  have ce : Continuous (fun x => (unpack x).early) := by
    simp only [unpack, Point.early, gain]
    fun_prop
  have cs : Continuous (fun x => score D (unpack x)) := by
    simp only [score, finish, z, unpack, gain]
    fun_prop
  have compact : IsCompact S := isCompact_Icc.inter_right
    ((isClosed_eq cm continuous_const).inter (isClosed_le continuous_const ce))
  have lift (P : Point) (ok : valid D P) (h : d ≤ P.early) :
      ∃ x ∈ S, unpack x = P := by
    obtain ⟨x,hx,rfl⟩ := coords D P ok
    exact ⟨x, ⟨hx, ok.2.2.2.2.2.2, h⟩, rfl⟩
  obtain ⟨P,ok,h⟩ := full_backup D
  obtain ⟨x,hx,_⟩ := lift P ok (hd.trans_eq h.symm)
  obtain ⟨y,hy,best⟩ := compact.exists_isMaxOn ⟨x,hx⟩ cs.continuousOn
  have a := hy.1.1
  refine ⟨unpack y, ⟨a 0,a 1,a 2,a 3,a 4,a 5,hy.2.1⟩,hy.2.2,?_⟩
  intro Q hQ g
  obtain ⟨w,hw,rfl⟩ := lift Q hQ g
  exact best hw

/-- This is a maximum over weights and an attained minimum in each experiment. -/
theorem optimum {d : ℝ} (hd : d ≤ √D.t) :
    ∃ P : Point, valid D P ∧ d ≤ P.early ∧
      (∀ Q : Point, valid D Q → d ≤ Q.early → score D Q ≤ score D P) ∧
      IsLeast {p | Accessible D d p} ((1 - score D P) / 2) ∧
      IsLeast {p | Erased D d p} ((1 - score D P) / 2) := by
  obtain ⟨P,h,g,best⟩ := maximum D hd
  have low : IsLeast {p | Accessible D d p} ((1 - score D P) / 2) := by
    refine ⟨(frontier D _ _).mpr ⟨P,h,g,le_rfl⟩, ?_⟩
    intro p hp
    obtain ⟨Q,hQ,gQ,e⟩ := (frontier D d p).mp hp
    linarith only [best Q hQ gQ, e]
  exact ⟨P,h,g,best,low,by simpa only [recovery] using low⟩

/-! ## The three matrix tests after (B9) -/

/-- Each block is the nonnegativity test for one quadratic form. -/
structure Certificate (u v μ M : ℝ) : Prop where
  up : 0 < u
  vp : 0 < v
  mp : 0 ≤ μ
  c : Block (M - (D.r*u + D.t*v⁻¹))
    ((M - D.r*√D.t)/D.t - (D.r*u⁻¹ + D.t*v)) μ
  b : Block (M - v) ((M - D.r*√D.t)/D.t - v⁻¹) μ
  a : Block (M - u) ((M - D.r*√D.t)/D.t - u⁻¹) μ

theorem certificate_bound {u v μ M : ℝ} (h : Certificate D u v μ M)
    {P : Point} (ok : valid D P) {d : ℝ} (hd : d ≤ P.early) :
    score D P + μ*d ≤ M := by
  obtain ⟨hc,hb,ha,hu,hv,hw,eq⟩ := ok
  have hr := D.hr
  have ht := D.ht
  have A := h.c.support hc hu
  have B := h.b.support hb hv
  have C := h.a.support ha hw
  have E := amgm (x := D.r*P.c + P.a) (y := D.r*P.u + P.w) h.up
    (by positivity) (by positivity)
  have F := amgm (x := P.b + D.t*P.u) (y := P.v + D.t*P.c) h.vp
    (by positivity) (by positivity)
  have mass_y : (M - D.r*√D.t)/D.t * (P.u + P.v + P.w) =
      (M - D.r*√D.t) * z D P := by rw [z]; ring
  have w := mul_le_mul_of_nonneg_left hd h.mp
  unfold Point.early at w
  unfold score finish
  linarith only [w, A, B, C, E, F, mass_y, congrArg (M * ·) eq]

end Quantum.Spin.Weighted
