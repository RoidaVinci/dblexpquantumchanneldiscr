import Quantum.Spin.TwoCalls.Frontier

/-! # Constructing the readout and the attaining strategy -/

/-! ## Read -/

noncomputable section
open Real Set
open scoped InnerProductSpace
namespace Quantum.Spin
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

lemma bias_eq (M : H →ₗᵢ[ℂ] Double H) (x y : H) :
    bias M x y = ‖x‖^2+‖y‖^2-readError M x y := by
  have h (z : H) : ‖(M z).fst‖^2+‖(M z).snd‖^2=‖z‖^2 := by
    rw [← WithLp.prod_norm_sq_eq_of_L2 (M z),M.norm_map]
  have a := h (x+y)
  have b := h (x-y)
  rw [@norm_add_sq ℂ] at a
  rw [@norm_sub_sq ℂ] at b
  unfold bias readError
  linarith only [a,b]

lemma norm_sum (x y : H) : ‖x+y‖^2 + ‖x-y‖^2 = 2*(‖x‖^2+‖y‖^2) := by
  rw [@norm_add_sq ℂ,@norm_sub_sq ℂ];ring

/-- Two real-overlap components can saturate the binary bias bound. -/
theorem read_real [FiniteDimensional ℂ H] (x y : H) (h : ⟪x,y⟫_ℂ = ⟪y,x⟫_ℂ) :
    ∃ M : H →ₗᵢ[ℂ] Double H, bias M x y = gain (‖x‖^2) (‖y‖^2) := by
  by_cases hx : x = 0
  · subst x; exact ⟨injectFirst,by simp [bias,gain,injectFirst,both]⟩
  by_cases hy : y = 0
  · subst y; exact ⟨injectFirst,by simp [bias,gain,injectFirst,both]⟩
  let a := ‖x‖
  let b := ‖y‖
  have ha : 0 < a := norm_pos_iff.mpr hx
  have hb : 0 < b := norm_pos_iff.mpr hy
  let X := (↑(a⁻¹):ℂ) • x
  let Y := (↑(b⁻¹):ℂ) • y
  have nx : ‖X‖ = 1 := by simp [X,norm_smul,a,hx]
  have ny : ‖Y‖ = 1 := by simp [Y,norm_smul,b,hy]
  have xx : (↑a:ℂ) • X = x := by simp [X,smul_smul,ha.ne']
  have yy : (↑b:ℂ) • Y = y := by simp [Y,smul_smul,hb.ne']
  have eq : ⟪X,Y⟫_ℂ = ⟪Y,X⟫_ℂ := by
    simp only [X,Y,inner_smul_left,inner_smul_right,Complex.conj_ofReal,h];ring
  let P := (1/2:ℂ) • (X+Y)
  let N := (1/2:ℂ) • (X-Y)
  have pn : ‖P‖^2+‖N‖^2 = 1 := by
    have u := norm_sum X Y
    rw [nx,ny] at u
    unfold P N
    rw [norm_smul,norm_smul,mul_pow,mul_pow,← mul_add,u]
    norm_num
  have ip : ⟪X,Y⟫_ℂ = ⟪P,P⟫_ℂ + ⟪N,-N⟫_ℂ := by
    rw [inner_neg_right]
    unfold P N
    have innerHalf (u : H) : ⟪(1/2:ℂ) • u,(1/2:ℂ) • u⟫_ℂ = (1/4:ℂ)*⟪u,u⟫_ℂ := by
      rw [inner_smul_left,inner_smul_right,map_div₀,map_one,
        show (starRingEnd ℂ) 2 = 2 by rw [show (2:ℂ) = 1+1 by norm_num,map_add,map_one]]
      ring
    rw [innerHalf,innerHalf,inner_add_left,inner_add_right,inner_add_right,inner_sub_left,
      inner_sub_right,inner_sub_right,eq]
    norm_num; ring
  obtain ⟨M,h1,h2⟩ := split_pair X Y P N P (-N) (by rw [nx,pn];norm_num)
    (by rw [ny,norm_neg,pn];norm_num) ip
  have ux : M x = (↑a:ℂ) • both P N := by rw [← h1,← map_smul,xx]
  have uy : M y = (↑b:ℂ) • both P (-N) := by rw [← h2,← map_smul,yy]
  have s : (M (x+y)).snd = (↑(a-b):ℂ) • N := by
    rw [map_add,ux,uy,Complex.ofReal_sub,sub_smul]
    change (↑a:ℂ) • N + (↑b:ℂ) • (-N) = _
    rw [smul_neg,sub_eq_add_neg]
  have t : (M (x-y)).fst = (↑(a-b):ℂ) • P := by
    rw [map_sub,ux,uy,Complex.ofReal_sub,sub_smul];rfl
  refine ⟨M,?_⟩
  rw [bias_eq,readError,s,t,norm_smul _ N,norm_smul _ P,mul_pow,mul_pow,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,gain,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (norm_nonneg _)]
  change a^2+b^2-((a-b)^2*‖N‖^2+(a-b)^2*‖P‖^2)=2*(a*b)
  linear_combination -(a-b)^2*pn

theorem endRead [FiniteDimensional ℂ H] (x y : H) (h : ⟪x,y⟫_ℂ = ⟪y,x⟫_ℂ) :
    ∃ M : Circuit balanced H 0, ‖x‖^2+‖y‖^2-M.error x y = gain (‖x‖^2) (‖y‖^2) := by
  obtain ⟨M,hM⟩ := read_real x y h
  exact ⟨.read M,(bias_eq M x y).symm.trans hM⟩

end Quantum.Spin

end

/-! ## Achieve -/

noncomputable section
open Real Set
open scoped InnerProductSpace
namespace Quantum.Spin

lemma front_sq {p : ℝ} (h : 0 ≤ p) : ‖front p‖^2 = p := by
  simp [front,sq_abs,Real.sq_sqrt h]
lemma back_sq {p : ℝ} (h : 0 ≤ p) : ‖back p‖^2 = p := by
  simp [back,sq_abs,Real.sq_sqrt h]
lemma orth (p m : ℝ) : ⟪front p,back m⟫_ℂ = 0 := by simp [front,back,both]
lemma orth' (p m : ℝ) : ⟪back m,front p⟫_ℂ = 0 := by simp [front,back,both]
lemma Xgain {p m : ℝ} (hp : 0 ≤ p) (_hm : 0 ≤ m) : bias Xbasis (front p) (back m) = gain p m := by
  rw [bias,Xbasis]
  change ((‖amp (1/2) ((↑(√p):ℂ)+0+(0+↑(√m)))‖^2-‖amp (1/2) ((↑(√p):ℂ)+0-(0+↑(√m)))‖^2) -
    (‖amp (1/2) ((↑(√p):ℂ)-0+(0-↑(√m)))‖^2-‖amp (1/2) ((↑(√p):ℂ)-0-(0-↑(√m)))‖^2))/2 = _
  simp only [amp_sq (by norm_num : 0 ≤ (1:ℝ)/2),add_zero,zero_add,zero_sub,sub_zero,
    ← sub_eq_add_neg,sub_neg_eq_add,← Complex.ofReal_sub,← Complex.ofReal_add,
    Complex.norm_real,Real.norm_eq_abs,sq_abs,gain,Real.sqrt_mul hp]
  ring

lemma normalize3 {a b c p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (eq : a+b+c=p) :
    ∃ x y z : ℝ, x^2+y^2+z^2=1 ∧ x*√p=√a ∧ y*√p=√b ∧ z*√p=√c := by
  obtain ⟨u,z,h,i,j⟩ := splitWeights (add_nonneg ha hb) hc eq
  obtain ⟨x,y,k,l,m⟩ := splitWeights ha hb rfl
  exact ⟨x*u,y*u,z,by rw [mul_pow,mul_pow,← add_mul,k,one_mul,h],
    by rw [mul_assoc,i,l],by rw [mul_assoc,i,m],j⟩

def diag (u v : ℝ) : Bit →ₗ[ℂ] Bit where
  toFun x := both ((u:ℂ)*x.fst) ((v:ℂ)*x.snd)
  map_add' := by intros; apply WithLp.ofLp_injective 2; simp [both,mul_add]
  map_smul' := by intros; apply WithLp.ofLp_injective 2; simp [both,mul_left_comm]

def tag (a b c u v w : ℝ) (h : a^2+b^2+c^2=1) (g : u^2+v^2+w^2=1) : Prep Bit Bit where
  c := diag a u
  b := diag b v
  a := diag c w
  mass x := by
    change ‖both ((a:ℂ)*x.fst) ((u:ℂ)*x.snd)‖^2 + ‖both ((b:ℂ)*x.fst) ((v:ℂ)*x.snd)‖^2 +
      ‖both ((c:ℂ)*x.fst) ((w:ℂ)*x.snd)‖^2 = ‖x‖^2
    simp only [both_norm,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    rw [WithLp.prod_norm_sq_eq_of_L2 x]
    linear_combination ‖x.fst‖^2 * h + ‖x.snd‖^2 * g

lemma diag_front {a x p : ℝ} (b : ℝ) (h : a*√p=√x) : diag a b (front p) = front x := by
  simp [diag,front,both,← Complex.ofReal_mul,h]
lemma diag_back {b x p : ℝ} (a : ℝ) (h : b*√p=√x) : diag a b (back p) = back x := by
  simp [diag,back,both,← Complex.ofReal_mul,h]

theorem make_tag {P : Point} (h : P.ok) :
    ∃ T : Prep Bit Bit,
    let x := front (1-P.z)
    let y := back (P.z/2)
    T.c x = front P.c ∧ T.b x = front P.b ∧ T.a x = front P.a ∧
    T.c y = back P.u ∧ T.b y = back P.v ∧ T.a y = back P.w := by
  obtain ⟨hc,hb,ha,hu,hv,hw,eq⟩ := h
  obtain ⟨a,b,c,h₁,i,j,k⟩ := normalize3 hc hb ha (show P.c+P.b+P.a=1-P.z by linarith)
  obtain ⟨u,v,w,h₂,l,m,n⟩ := normalize3 hu hv hw (show P.u+P.v+P.w=P.z/2 by rw [Point.z];ring)
  exact ⟨tag a b c u v w h₁ h₂,diag_front _ i,diag_front _ j,diag_front _ k,
    diag_back _ l,diag_back _ m,diag_back _ n⟩

def outside {H G K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (T : Prep H G) (M : G →ₗᵢ[ℂ] Double K) (x y : H) :=
  bias M (T.c x) (T.c y) + bias M (T.b x) (T.b y) + bias M (T.a x) (T.a y)

theorem last_pair (P : Point) (ok : P.ok) :
    ∃ (T : Prep Bit Bit) (L R : Circuit balanced (Double Bit) 0),
    let x := front (1-P.z)
    let y := back (P.z/2)
    P.early = outside T Xbasis x y ∧
    1-P.z+P.z/2-(Circuit.call T L R).error x y = finish P := by
  obtain ⟨T,h⟩ := make_tag ok
  let x := front (1-P.z)
  let y := back (P.z/2)
  obtain ⟨c,b,a,u,v,w⟩ := h
  obtain ⟨hc,hb,ha,hu,hv,hw,eq⟩ := ok
  have hx : 0 ≤ 1-P.z := by linarith
  have hy : 0 ≤ P.z/2 := by unfold Point.z; positivity
  have A : ⟪T.A balanced x,T.A balanced y⟫_ℂ = ⟪T.A balanced y,T.A balanced x⟫_ℂ := by
    simp only [Prep.A,x,y,c,a,u,w,both_inner,amp,inner_smul_left,inner_smul_right,orth,orth',mul_zero]
  have B : ⟪T.B balanced x y,T.B balanced y x⟫_ℂ = ⟪T.B balanced y x,T.B balanced x y⟫_ℂ := by
    simp only [Prep.B,x,y,c,b,u,v,both_inner,amp,inner_smul_left,inner_smul_right,orth,orth',mul_zero]
  obtain ⟨L,hL⟩ := endRead _ _ A
  obtain ⟨R,hR⟩ := endRead _ _ B
  refine ⟨T,L,R,?_,?_⟩
  · rw [outside,c,b,a,u,v,w,Xgain hc hu,Xgain hb hv,Xgain ha hw];rfl
  · have g := T.conserve balanced x y
    rw [show ‖x‖^2 = _ from front_sq hx,show ‖y‖^2 = _ from back_sq hy] at g
    change _ - (Circuit.call T L R).error x y = _
    rw [Circuit.error,← g,add_sub_add_comm,hL,hR,T.A_sq,T.A_sq,T.B_sq,T.B_sq]
    simp only [x,y,c,b,a,u,v,w,front_sq hc,front_sq hb,front_sq ha,back_sq hu,back_sq hv,back_sq hw,
      balanced,one_div,inv_mul_eq_div,finish]

theorem attain_two (P : Point) (ok : P.ok) :
    ∃ (T : Prep Bit ℂ) (A : Circuit balanced Bit 1) (U : Prep Bit Bit)
      (L R : Circuit balanced (Double Bit) 0),
    P.early = outside U Xbasis (T.B balanced (front 1) 0) (T.B balanced 0 (front 1)) ∧
    (Circuit.call T A (.call U L R)).error (front 1) 0 / 2 = P.intact := by
  obtain ⟨U,L,R,h,k⟩ := last_pair P ok
  obtain ⟨hc,hb,ha,hu,hv,hw,eq⟩ := ok
  have hz : 0 ≤ P.z := by unfold Point.z; positivity
  have hx : 0 ≤ 1-P.z := by linarith
  let T := encoder (√P.z) (√(1-P.z)) (by rw [Real.sq_sqrt hz,Real.sq_sqrt hx];ring)
  have ta : T.A balanced (front 1) = front (P.z/2) := by
    rw [show P.z/2=1/2*P.z by ring]
    simp [T,encoder,Prep.A,balanced,amp,front,both]
    rfl
  have tz : T.A balanced 0 = 0 := by apply WithLp.ofLp_injective 2;simp [Prep.A,amp,both]
  have tb : T.B balanced (front 1) 0 = front (1-P.z) := by simp [T,encoder,Prep.B,amp,front,both]
  have td : T.B balanced 0 (front 1) = back (P.z/2) := by
    rw [show P.z/2=1/2*P.z by ring]
    simp [T,encoder,Prep.B,balanced,amp,front,back,both]
  have pol : Play balanced 1 (P.z/2) 0 (P.z/2 - gain (P.z/4) (P.z/8)) := by
    have a := lastPlay (p:=P.z/8) (m:=0) (by positivity) le_rfl
    have b := lastPlay (p:=P.z/4) (m:=P.z/8) (by positivity) (by positivity)
    have e : balanced.r*(P.z/4)=P.z/8 := by simp [balanced];ring
    have f : balanced.t*(P.z/4)=P.z/8 := e
    rw [← e] at a
    rw [← f] at b
    convert Play.step (by positivity : 0 ≤ P.z/4) (by positivity : 0 ≤ P.z/4) le_rfl
      (by ring : P.z/4+P.z/4=P.z/2) a b using 1
    rw [e,f];simp [gain];ring
  obtain ⟨A,g⟩ := pol.circuit
  rw [show back 0 = 0 by apply WithLp.ofLp_injective 2;simp [back,both]] at g
  refine ⟨T,A,U,L,R,by rwa [tb,td],?_⟩
  rw [Circuit.error,ta,tz,tb,td,g,Point.intact,Point.good]
  unfold finish at k
  linarith only [k]

end Quantum.Spin

end
