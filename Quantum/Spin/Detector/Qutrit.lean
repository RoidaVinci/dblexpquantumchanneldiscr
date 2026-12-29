import Quantum.Spin.Optimum.Rate
import Quantum.Adaptive.Physical.PhysicalAllClean

/-! # The balanced qutrit and its physical implementation -/

/-! ## Physical -/

noncomputable section
open Real Set Finset Quantum.Height Quantum.QutritDevice
namespace Quantum.Spin

def admits (n : ℕ) (p m e : ℝ) := ∃ u, Run balanced n p m e u

lemma pad {p m e : ℝ} (hp : 0 ≤ p) (hm : 0 ≤ m) (he : (√p-√m)^2 ≤ e) (n : ℕ) :
    admits n p m e := by
  induction n generalizing p m e with
  | zero => exact ⟨0,.leaf hp hm he⟩
  | succ n ih =>
    obtain ⟨i,x⟩ := ih (p:=0) (m:=0) (e:=0) le_rfl le_rfl (by simp)
    obtain ⟨j,y⟩ := ih hp hm he
    have z := Run.step (D:=balanced) (c:=0) (a:=0) (u:=0) (w:=0) le_rfl hp le_rfl le_rfl hm le_rfl
      (by simpa using x : Run balanced n _ _ 0 i) (by simpa using y : Run balanced n _ _ e j)
    exact ⟨_,by simpa only [zero_add,add_zero] using z⟩

lemma collect {L : Type} {n : ℕ} {p m e : L → ℝ} (h : ∀ i, admits n (p i) (m i) (e i))
    (S : Finset L) : admits n (∑ i ∈ S, p i) (∑ i ∈ S, m i) (∑ i ∈ S, e i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [sum_empty]; exact pad le_rfl le_rfl (by simp) n
  | @insert i s hi ih =>
    obtain ⟨u,x⟩ := h i
    obtain ⟨v,y⟩ := ih
    simp only [sum_insert hi]
    exact ⟨_,x.add y⟩

namespace Device
variable {K : Type} [Fintype K]
def c (x : Ref K Q) := ∑ i, ‖(x i).fst.fst‖^2
def b (x : Ref K Q) := ∑ i, ‖(x i).fst.snd‖^2
def a (x : Ref K Q) := ∑ i, ‖(x i).snd‖^2
def R (x y : Ref K Q) := vec fun i => ket (x i).fst.snd 0 (Qutrit.half (y i).fst.fst)

lemma mass (x : Ref K Q) : c x + b x + a x = ‖x‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2];simp only [qnorm,sum_add_distrib,c,b,a]

lemma left (x : Ref K Q) : ‖amplify common x‖^2 = balanced.r*c x + a x := by
  simp only [amplify,LinearMap.coe_mk,AddHom.coe_mk,vec_mass,Height.mass,Function.comp_apply,
    common,ket_norm,Qutrit.half_sq,norm_zero,zero_pow (by decide : 2≠0),add_zero,c,a,balanced,mul_sum,
    ← sum_add_distrib]
  apply sum_congr rfl
  intros; ring

lemma right (x y : Ref K Q) : ‖R x y‖^2 = b x + balanced.t*c y := by
  simp only [R,vec_mass,Height.mass,ket_norm,Qutrit.half_sq,norm_zero,zero_pow (by decide : 2≠0),
    add_zero,b,c,balanced,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intros; ring

omit [Fintype K] in
lemma pos (x y : Ref K Q) : amplify (signed true) (x+y) = R x y + R y x := by
  ext i
  apply WithLp.ofLp_injective 2
  simp [amplify,vec,signed,ket,both,Qutrit.half,R,mul_add,add_comm]
  apply WithLp.ofLp_injective 2
  simp

omit [Fintype K] in
lemma neg (x y : Ref K Q) : amplify (signed false) (x-y) = R x y - R y x := by
  ext i
  apply WithLp.ofLp_injective 2
  simp [amplify,vec,signed,ket,both,Qutrit.half,R,mul_sub,neg_sub]
  apply WithLp.ofLp_injective 2
  simp

end Device

open Device in
theorem physical_run {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] {n : ℕ} {f g : H → ℝ} (T : Hidden.Ideal plus minus H n f g) (x y : H) :
    admits n (‖x‖^2) (‖y‖^2) (f (x+y)+g (x-y)) := by
  induction T with
  | stop M n => exact pad (sq_nonneg _) (sq_nonneg _) (read_lower M x y) n
  | @record H G L _ _ _ _ _ _ _ n p q M _ ih =>
    have z := collect (fun i => ih i (M.A i x) (M.A i y)) univ
    simp only [sum_add_distrib,← map_add,← map_sub,M.total] at z
    exact z
  | @use K _ n p q _ ih =>
    obtain ⟨i,h⟩ := ih (amplify common x) (amplify common y)
    obtain ⟨j,k⟩ := ih (R x y) (R y x)
    rw [Device.left,Device.left,← map_add,← map_sub] at h
    rw [Device.right,Device.right,← Device.pos,← Device.neg] at k
    have r := Run.step (show 0 ≤ c x by unfold c; positivity) (show 0 ≤ b x by unfold b; positivity)
      (show 0 ≤ a x by unfold a; positivity) (show 0 ≤ c y by unfold c; positivity)
      (show 0 ≤ b y by unfold b; positivity) (show 0 ≤ a y by unfold a; positivity) h k
    rw [Device.mass,Device.mass,add_add_add_comm (p _)] at r
    simp only [after,Fintype.sum_bool]
    exact ⟨_,r⟩

theorem physical_lower (n : ℕ) {e : ℝ} (h : e ∈ Physical.risks plus minus 1 n) :
    Circuit.optimum balanced n ≤ e := by
  rw [Physical.risks_one] at h
  obtain ⟨H,_,_,_,p,q,x,T,hx,rfl⟩ := h
  have z := physical_run T x 0
  rw [hx,one_pow,norm_zero,zero_pow (by decide : 2 ≠ 0),add_zero,sub_zero] at z
  exact div_le_div_of_nonneg_right ((exact_optimum balanced n).1.2 z) (by norm_num)

end Quantum.Spin

end

/-! ## Implement -/

noncomputable section
open Real Set Finset Quantum.Height Quantum.QutritDevice Quantum.Hidden
open Quantum.Individual (Channel miss₀ miss₁)
namespace Quantum.Spin.Device

abbrev W := Ref (Fin 3) Q

def load (T : Prep Bit ℂ) : Bit →ₗ[ℂ] W where
  toFun u := vec ![ket (T.c u) 0 0, ket 0 (T.b u) 0, ket 0 0 (T.a u)]
  map_add' := by
    intro x y
    ext i
    fin_cases i <;> apply WithLp.ofLp_injective 2 <;> simp [vec,ket,both] <;>
      apply WithLp.ofLp_injective 2 <;> simp
  map_smul' := by
    intro k x
    ext i
    fin_cases i <;> apply WithLp.ofLp_injective 2 <;> simp [vec,ket,both] <;>
      apply WithLp.ofLp_injective 2 <;> simp

def encoderChannel (T : Prep Bit ℂ) : Channel Unit Bit W where
  A _ := load T
  total x := by
    simpa [load,vec_mass,Height.mass,Fin.sum_univ_three] using T.mass x

def extract (i : Fin 5) (x : W) : Bit :=
  ![both (x 0).fst.snd (x 2).fst.fst, both (x 1).fst.fst (x 0).snd,
    both (x 0).fst.fst (x 1).fst.snd, both (x 1).snd (x 2).fst.snd, both (x 2).snd 0] i

def decode : Channel (Fin 5) W Bit where
  A i := { toFun := extract i
           map_add' := by
             intro x y
             fin_cases i <;> apply WithLp.ofLp_injective 2 <;> simp [extract,both]
           map_smul' := by
             intro k x
             fin_cases i <;> apply WithLp.ofLp_injective 2 <;> simp [extract,both] }
  total x := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [Fin.sum_univ_succ,extract,qnorm]
    ring

def onB (T : Prep Bit ℂ) (p : Bool) (x : Bit) :=
  both (T.b x) (sgn p (amp balanced.t (T.c x)))

lemma recover (T : Prep Bit ℂ) (p : Bool) (x : Bit) (i : Fin 5) :
    decode.A i (amplify common (load T x)) = (if i = 0 then T.A balanced x else 0) ∧
    decode.A i (amplify (signed p) (load T x)) = (if i = 1 then onB T p x else 0) := by
  fin_cases i <;> constructor <;> apply WithLp.ofLp_injective 2 <;>
    simp +decide [decode,extract,amplify,common,signed,load,vec,Prep.A,ket,both,amp,balanced,
      Qutrit.half,sgn,onB]

def choose (f g : Bit → ℝ) (i : Fin 5) := if i = 1 then g else f

lemma recover_cost (T : Prep Bit ℂ) (p : Bool) (x : Bit) {f g : Bit → ℝ}
    (hf : f 0 = 0) (hg : g 0 = 0) :
    Control.branch (encoderChannel T) (fun _ => after (device p) (Control.branch decode (choose f g))) x =
    f (T.A balanced x) + g (onB T p x) := by
  simp only [Control.branch,Fintype.sum_unique,encoderChannel,after,Fintype.sum_bool,device,if_true,
    Bool.false_eq_true,if_false]
  simp only [(recover T p x _).1,(recover T p x _).2]
  simp +decide [Fin.sum_univ_succ,choose,hf,hg]

lemma at_zero {n : ℕ} {f g : Bit → ℝ} (h : Ideal plus minus Bit n f g) : f 0 = 0 ∧ g 0 = 0 := by
  have z := h.cost 0
  simp at z
  constructor <;> linarith

lemma combine {n : ℕ} {f g h k : Bit → ℝ} (T : Prep Bit ℂ)
    (L : Ideal plus minus Bit n f g) (R : Ideal plus minus Bit n h k) :
    Ideal plus minus Bit (n+1) (fun x => f (T.A balanced x)+h (onB T true x))
      (fun x => g (T.A balanced x)+k (onB T false x)) := by
  have d : ∀ i, Ideal plus minus Bit n (choose f h i) (choose g k i) := by
    intro i
    unfold choose
    split <;> assumption
  have z := Ideal.record (p:=fun _ => after plus (Control.branch decode (choose f h)))
    (q:=fun _ => after minus (Control.branch decode (choose g k))) (encoderChannel T)
    (fun _ => Ideal.use (Ideal.record decode d))
  have a := funext (fun x => recover_cost T true x (at_zero L).1 (at_zero R).1)
  have b := funext (fun x => recover_cost T false x (at_zero L).2 (at_zero R).2)
  rwa [← a,← b]

end Quantum.Spin.Device

namespace Quantum.Spin
open Device

def finalX : Bit →ₗᵢ[ℂ] Double Bit where
  toFun x := both (injectFirst (Xbasis x).fst) (injectFirst (Xbasis x).snd)
  map_add' := by intros; apply WithLp.ofLp_injective 2; simp [both]
  map_smul' := by
    intro k x
    apply WithLp.ofLp_injective 2
    simp [both]
    exact ⟨injectFirst.map_smul k _, injectFirst.map_smul k _⟩
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖both (injectFirst (Xbasis x).fst) (injectFirst (Xbasis x).snd)‖^2 = ‖x‖^2
    rw [both_norm,injectFirst.norm_map,injectFirst.norm_map,
      ← WithLp.prod_norm_sq_eq_of_L2 (Xbasis x),Xbasis.norm_map]

/-- Compile the real policy into the same physical test language used in the
classification theorem. The intermediate continuation domain is one qubit. -/
theorem Play.implement {n : ℕ} {p m e : ℝ} (h : Play balanced n p m e) :
    ∃ f g, Ideal plus minus Bit n f g ∧ f (front p + back m) + g (front p - back m) = e := by
  induction h with
  | read hp hm =>
    refine ⟨_,_,.stop finalX 0,?_⟩
    change ‖injectFirst (Xbasis _).snd‖^2+‖injectFirst (Xbasis _).fst‖^2 = _
    rw [injectFirst.norm_map,injectFirst.norm_map]
    exact Xerror _ _
  | @step n p m c b x y hc hb hm eq _ _ ih jh =>
    obtain ⟨f,g,L,l⟩ := ih
    obtain ⟨h,k,R,r⟩ := jh
    obtain ⟨a,d,ad,ac,db⟩ := splitWeights hc hb eq
    let T := encoder a d ad
    have ca : (a:ℂ)*↑(√p)=↑(√c) := by exact_mod_cast ac
    have bd : (d:ℂ)*↑(√p)=↑(√b) := by exact_mod_cast db
    have u : T.A balanced (front p + back m) = front (balanced.r*c)+back m := by
      apply WithLp.ofLp_injective 2
      simp [T,Prep.A,front,back,encoder,both,amp,ca,Real.sqrt_mul balanced.hr.le]
      exact zero_add _
    have v : T.A balanced (front p - back m) = front (balanced.r*c)-back m := by
      apply WithLp.ofLp_injective 2
      simp [T,Prep.A,front,back,encoder,both,amp,ca,Real.sqrt_mul balanced.hr.le]
      exact zero_sub _
    have s : onB T true (front p + back m) = front b + back (balanced.t*c) := by
      apply WithLp.ofLp_injective 2
      simp [T,onB,front,back,encoder,both,amp,sgn,ca,bd,Real.sqrt_mul balanced.ht.le]
    have t : onB T false (front p - back m) = front b - back (balanced.t*c) := by
      apply WithLp.ofLp_injective 2
      simp [T,onB,front,back,encoder,both,amp,sgn,ca,bd,Real.sqrt_mul balanced.ht.le]
    refine ⟨_,_,Device.combine T L R,?_⟩
    rw [u,v,s,t,add_add_add_comm,l,r]

theorem physical_optimal (n : ℕ) :
    IsLeast (Physical.risks plus minus 1 n) (Circuit.optimum balanced n) := by
  refine ⟨?_,fun _ h => physical_lower n h⟩
  rw [Physical.risks_one]
  obtain ⟨f,g,T,h⟩ := (optimalPolicy balanced n).implement
  have z : back 0 = 0 := by apply WithLp.ofLp_injective 2; simp [back,both]
  rw [z,add_zero,sub_zero] at h
  refine ⟨Bit,inferInstance,inferInstance,inferInstance,f,g,front 1,T,?_,?_⟩
  · apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    simp [front]
  · rw [h];rfl

theorem physical_eq (n : ℕ) : Physical.optimum plus minus 1 n = Circuit.optimum balanced n :=
  (physical_optimal n).csInf_eq

end Quantum.Spin

end
