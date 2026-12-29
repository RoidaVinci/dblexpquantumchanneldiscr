import Quantum.Spin.TwoCalls.Backup
import Quantum.Spin.Detector.SpinGates
import Quantum.Memory.Sharing.SharingForms

/-! # Announced loss and the endpoint of the frontier -/

/-! ## Erasure -/

noncomputable section
open Real Set Finset Quantum.Sharing
namespace Quantum.Spin
variable {H G K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [NormedAddCommGroup K] [InnerProductSpace ℂ K]

def vote (M : G →ₗᵢ[ℂ] Double K) (x : G) := ‖(M x).fst‖^2 - ‖(M x).snd‖^2

lemma filtered_mass (V : G →ₗ[ℂ] K) (u v : G) :
    (∑ j : Bool, ‖V (amp (1/2) (u + sgn j v))‖^2) = ‖V u‖^2 + ‖V v‖^2 := by
  have f (j : Bool) : V (sgn j v) = sgn j (V v) := by cases j <;> simp [sgn]
  simpa only [amp,map_smul,map_add,f] using sign_mass (V u) (V v)

lemma votes (M : G →ₗᵢ[ℂ] Double K) (u v : G) :
    (∑ j : Bool, vote M (amp (1/2) (u + sgn j v))) = vote M u + vote M v := by
  unfold vote
  rw [sum_sub_distrib,← add_sub_add_comm]
  exact congrArg₂ (· - ·) (filtered_mass (leftMap M) u v) (filtered_mass (rightMap M) u v)

lemma vote_amp (M : G →ₗᵢ[ℂ] Double K) {r : ℝ} (hr : 0 ≤ r) (x : G) :
    vote M (amp r x) = r * vote M x := by
  rw [vote,vote,mul_sub]
  have e (V : G →ₗ[ℂ] K) : ‖V (amp r x)‖^2 = r * ‖V x‖^2 := by
    rw [show V (amp r x) = amp r (V x) from V.map_smul _ _,amp_sq hr]
  exact congrArg₂ (· - ·) (e (leftMap M)) (e (rightMap M))

/-- The hidden sign is summed out before the letter-dependent readout. -/
def erased (D : Optics) (T : Prep H G) (V : Bool → G →ₗᵢ[ℂ] Double K) (x y : H) :=
  ((∑ l : Bool, ∑ j : Bool, vote (V l) (row D T true l j (x+y))) -
   (∑ l : Bool, ∑ j : Bool, vote (V l) (row D T false l j (x-y))))/2

theorem erased_bias (D : Optics) (T : Prep H G) (V : Bool → G →ₗᵢ[ℂ] Double K) (x y : H) :
    erased D T V x y = D.r*bias (V true) (T.c x) (T.c y) + D.t*bias (V false) (T.c x) (T.c y)
      + bias (V false) (T.b x) (T.b y) + bias (V true) (T.a x) (T.a y) := by
  have n (M : G →ₗᵢ[ℂ] Double K) (z : G) : vote M (-z) = vote M z := by simp [vote]
  have e (M : G →ₗᵢ[ℂ] Double K) (u v : G) : bias M u v = (vote M (u+v)-vote M (u-v))/2 := rfl
  rw [erased,Fintype.sum_bool,Fintype.sum_bool (f:=fun l => ∑ j : Bool, vote (V l) (row D T false l j (x-y)))]
  simp only [row,if_true,Bool.false_eq_true,if_false,votes,vote_amp _ D.hr.le,vote_amp _ D.ht.le,
    e,map_add,map_sub]
  simp only [sgn,if_true,Bool.false_eq_true,if_false,n]
  ring

theorem no_letter_needed (D : Optics) (T : Prep H G) (M : G →ₗᵢ[ℂ] Double K) (x y : H) :
    erased D T (fun _ => M) x y = outside T M x y := by
  rw [erased_bias,← add_mul,D.total,one_mul,outside]

theorem erased_bound (D : Optics) (T : Prep H G) (V : Bool → G →ₗᵢ[ℂ] Double K) (x y : H) :
    ∃ b, BackupTest T x y b ∧ erased D T V x y ≤ b := by
  rw [erased_bias]
  let a := bias (V true) (T.c x) (T.c y)
  let b := bias (V false) (T.c x) (T.c y)
  rcases le_total a b with h|h
  · refine ⟨_,⟨K,inferInstance,inferInstance,V false,V false,V true,rfl⟩,?_⟩
    refine add_le_add (add_le_add ?_ le_rfl) le_rfl
    change D.r*a+D.t*b ≤ b
    linarith only [mul_le_mul_of_nonneg_left h D.hr.le,congrArg (· * b) D.total]
  · refine ⟨_,⟨K,inferInstance,inferInstance,V true,V false,V true,rfl⟩,?_⟩
    refine add_le_add (add_le_add ?_ le_rfl) le_rfl
    change D.r*a+D.t*b ≤ a
    linarith only [mul_le_mul_of_nonneg_left h D.ht.le,congrArg (· * a) D.total]

/-- On the first A branch both inputs coincide. Every decoder on that
branch contributes zero bias, so only its intact continuation appears. -/
def Recoverable (d p : ℝ) := ∃ (H G K J : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (_ : NormedAddCommGroup G) (_ : InnerProductSpace ℂ G) (_ : NormedAddCommGroup K)
    (_ : InnerProductSpace ℂ K) (_ : NormedAddCommGroup J) (_ : InnerProductSpace ℂ J)
    (T : Prep H G) (A : Circuit balanced (Double G) 1) (U : Prep (Double G) K)
    (L R : Circuit balanced (Double K) 0) (x : H) (V : Bool → K →ₗᵢ[ℂ] Double J),
    ‖x‖=1 ∧ d ≤ erased balanced U V (T.B balanced x 0) (T.B balanced 0 x) ∧
    (Circuit.call T A (.call U L R)).error x 0 / 2 ≤ p

theorem erasure_frontier (d p : ℝ) : Recoverable d p ↔ Feasible d p := by
  constructor
  · rintro ⟨H,G,K,J,_,_,_,_,_,_,_,_,T,A,U,L,R,x,V,hx,hd,he⟩
    obtain ⟨b,w,e⟩ := erased_bound balanced U V (T.B balanced x 0) (T.B balanced 0 x)
    exact ⟨H,G,K,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
      inferInstance,T,A,U,L,R,x,b,hx,hd.trans e,w,he⟩
  · intro h
    obtain ⟨P,hP,g,l⟩ := (frontier d p).mp h
    obtain ⟨T,A,U,L,R,w,e⟩ := attain_two P hP
    refine ⟨Bit,ℂ,Bit,ℂ,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
      inferInstance,inferInstance,inferInstance,T,A,U,L,R,front 1,fun _ => Xbasis,
      by simp [front,both],?_,e.trans_le l⟩
    rwa [no_letter_needed,← w]

theorem announced_one_in_nine :
    (∀ d p : ℝ, Recoverable d p → 0.05227675144838 < average d p) ∧
    ∃ d p : ℝ, Recoverable d p ∧ average d p < 0.05227675144840 ∧
      p ∈ Set.Ioo 0.0371840356188 0.0371840356189 ∧ (1-d)/2 ∈ Set.Ioo 0.1730184780848 0.1730184780850 := by
  simpa only [erasure_frontier] using one_in_nine

end Quantum.Spin

end

/-! ## Endpoint -/

noncomputable section
open Real Set
namespace Quantum.Spin.Endpoint

lemma ratio {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    √2*gain x y ≤ x+2*y ∧ (x+2*y ≤ √2*gain x y → x=2*y) := by
  have h := (show Block 1 2 (√2) from ⟨by norm_num,by norm_num,by norm_num⟩).support hx hy
  rw [one_mul] at h
  refine ⟨h,fun r => ?_⟩
  have q := congrArg (· ^2) (le_antisymm h r)
  rw [mul_pow,Real.sq_sqrt (by norm_num),gain_sq hx hy] at q
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith only [q] : (x-2*y)^2=0))

lemma hsq : √2*√(1/2) = 1 := by rw [← Real.sqrt_mul (by norm_num)];norm_num

lemma forced {P : Point} (ok : P.ok) (high : √(1/2) ≤ P.early) :
    P.c=2*P.u ∧ P.b=2*P.v ∧ P.a=2*P.w ∧ P.z=1/2 := by
  obtain ⟨hc,hb,ha,hu,hv,hw,h⟩ := ok
  have g := mul_le_mul_of_nonneg_left high (Real.sqrt_nonneg 2)
  rw [hsq,Point.early] at g
  obtain ⟨c,C⟩ := ratio hc hu
  obtain ⟨b,B⟩ := ratio hb hv
  obtain ⟨a,A⟩ := ratio ha hw
  unfold Point.z at h ⊢
  have p := C (by linarith)
  have q := B (by linarith)
  have r := A (by linarith)
  exact ⟨p,q,r,by linarith⟩

lemma exact_gain {x y a : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 ≤ a) (e : 2*a^2 = 4*x*y) :
    gain x y = √2*a := by
  apply (sq_eq_sq₀ (gain_nonneg _ _) (by positivity)).mp
  rw [gain_sq hx hy,mul_pow,Real.sq_sqrt (by norm_num),e]

lemma upper {P : Point} (ok : P.ok) (high : √(1/2) ≤ P.early) : P.good ≤ √2*(31/48) := by
  obtain ⟨c,b,a,z⟩ := forced ok high
  obtain ⟨hc,hb,ha,hu,hv,hw,h⟩ := ok
  have first := exact_gain (x:=P.z/4) (y:=P.z/8) (a:=1/8) (by rw [z];norm_num)
    (by rw [z];norm_num) (by norm_num) (by rw [z];norm_num)
  have second := exact_gain (x:=P.c/2+P.a) (y:=P.u/2+P.w) (a:=P.u+2*P.w)
    (by positivity) (by positivity) (by positivity) (by rw [c,a];ring)
  have last := (show Block (2/3) (3/4) (√(1/2)) from
    ⟨by norm_num,by norm_num,by rw [Real.sq_sqrt (by norm_num)];norm_num⟩).support
    (show 0 ≤ P.b+P.u/2 by positivity) (show 0 ≤ P.v+P.c/2 by positivity)
  have v := mul_le_mul_of_nonneg_left last (Real.sqrt_nonneg 2)
  rw [← mul_assoc,hsq,one_mul] at v
  rw [Point.good,first,second]
  rw [b,c] at v ⊢
  unfold Point.z at z
  linarith only [v,congrArg (fun t => √2*t) z,mul_nonneg (Real.sqrt_nonneg 2) hw]

def point : Point := ⟨7/24,5/24,0,7/48,5/48,0⟩

lemma witness : point.ok ∧ point.early = √(1/2) ∧ point.good = √2*(31/48) := by
  refine ⟨by norm_num [Point.ok,Point.z,point],?_,?_⟩
  · simp only [Point.early,point]
    rw [exact_gain (a:=7/24) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      exact_gain (a:=5/24) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    have e : √(1/2)=√2/2 := by
      apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
      rw [div_pow,Real.sq_sqrt (by norm_num),Real.sq_sqrt (by norm_num)];ring
    rw [e];simp [gain];ring
  · simp only [Point.good,Point.z,point]
    rw [exact_gain (a:=1/8) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      exact_gain (a:=7/48) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      exact_gain (a:=3/8) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    ring

theorem best : IsLeast {p | Feasible (√(1/2)) p} ((1-√2*(31/48))/2) := by
  refine ⟨(frontier _ _).mpr ⟨point,witness.1,witness.2.1.ge,by rw [Point.intact,witness.2.2]⟩,?_⟩
  intro p h
  obtain ⟨P,ok,d,e⟩ := (frontier _ _).mp h
  rw [Point.intact] at e;linarith only [upper ok d,e]

end Quantum.Spin.Endpoint

end
