import Quantum.Spin.Memory.Dephasing
import Quantum.Spin.Records.LastSign
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! # A phase channel with an unused level and a repeated test -/

/-! ## Reset -/

noncomputable section
open Real Set Filter Topology Quantum.Individual
namespace Quantum.Spin.Phase

abbrev Three := WithLp 2 (Bit × ℂ)
def embed : Bit →ₗᵢ[ℂ] Three := Circuit.padL

def reset : Channel Bool Three Bit where
  A j := if j then
    { toFun := fun x => x.fst
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
    else
    { toFun := fun x => both x.snd 0
      map_add' := by intros; apply WithLp.ofLp_injective 2; simp [both]
      map_smul' := by intros; apply WithLp.ofLp_injective 2; simp [both] }
  total x := by
    rw [Fintype.sum_bool, WithLp.prod_norm_sq_eq_of_L2 x]
    change ‖x.fst‖^2 + ‖both x.snd 0‖^2 = _
    simp

def padded (p : ℝ) (f : Bit → ℝ) (x : Three) := ∑ j, noise p f (reset.A j x)

/-- Resetting the unused level before phase noise simulates the larger
memory. Encoding into the first two levels simulates the smaller one. -/
theorem reset_simulation (p : ℝ) (f : Bit → ℝ) (h : f 0 = 0) (x : Bit) :
    reset.A true (embed x) = x ∧ reset.A false (embed x) = 0 ∧
    padded p f (embed x) = noise p f x := by
  have a : reset.A true (embed x) = x := rfl
  have b : reset.A false (embed x) = 0 := by
    change both (0:ℂ) 0 = 0
    apply WithLp.ofLp_injective 2; simp [both]
  have c : flip 0 = 0 := by apply WithLp.ofLp_injective 2; simp [flip,both]
  refine ⟨a,b,?_⟩
  rw [padded,Fintype.sum_bool,a,b]
  simp [noise,c,h]

/-- The closed expression quoted for the capacity of a phase-flip channel. -/
def rate (p : ℝ) := 1 + (p*log p + (1-p)*log (1-p))/log 2

theorem rate_limit : Tendsto rate (𝓝[>] 0) (𝓝 1) := by
  have h : Continuous rate := continuous_const.add
    ((Real.continuous_mul_log.add (Real.continuous_mul_log.comp
      (continuous_const.sub continuous_id))).div_const _)
  have e : rate 0 = 1 := by simp [rate]
  simpa only [ContinuousWithinAt,e] using (h.continuousAt (x:=0)).continuousWithinAt (s:=Ioi 0)

theorem almost_one {ε : ℝ} (he : 0 < ε) :
    ∃ p ∈ Ioo (0:ℝ) (1/2), 1-ε < rate p := by
  have a := rate_limit.eventually (lt_mem_nhds (show 1-ε < 1 by linarith))
  have b : ∀ᶠ p : ℝ in 𝓝[>] 0, p < 1/2 :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))
  obtain ⟨p,hp,hq,hr⟩ := (eventually_mem_nhdsWithin.and (b.and a)).exists
  exact ⟨p,⟨hp,hq⟩,hr⟩

end Quantum.Spin.Phase

end

/-! ## Repeat -/

noncomputable section
open Real Set Finset Quantum.Individual
namespace Quantum.Spin.Phase

def scaleMap (r : ℝ) : Bit →ₗ[ℂ] Bit := (↑(√r):ℂ) • LinearMap.id

def probe : Prep Bit Bit where
  c := scaleMap (2/3)
  b := scaleMap (1/3)
  a := 0
  mass x := by
    change ‖amp (2/3) x‖^2 + ‖amp (1/3) x‖^2 + ‖(0:Bit)‖^2 = _
    rw [amp_sq (by norm_num),amp_sq (by norm_num),norm_zero];ring

def splitA : Channel Bool (Double Bit) Bit where
  A j := if j then
    { toFun x := x.snd, map_add' := by intros;rfl, map_smul' := by intros;rfl }
    else { toFun x := x.fst, map_add' := by intros;rfl, map_smul' := by intros;rfl }
  total x := by
    rw [Fintype.sum_bool,WithLp.prod_norm_sq_eq_of_L2 x,add_comm];rfl

def splitB : Channel Bool (Double Bit) Bit where
  A j := {
    toFun x := amp (1/2) (x.fst + sgn j x.snd)
    map_add' := by cases j <;> intros <;> simp [amp,sgn,smul_add] <;> abel
    map_smul' := by cases j <;> intro z x <;>
      simp [amp,sgn,smul_add,smul_comm _ z] }
  total x := (sign_mass x.fst x.snd).trans (WithLp.prod_norm_sq_eq_of_L2 x).symm

lemma arm (x : Bit) : amp (1/2) (amp (2/3) x) = amp (1/3) x := by
  rw [amp,amp,amp,smul_smul,← Complex.ofReal_mul,← Real.sqrt_mul (by norm_num)]
  norm_num

lemma response (p i : Bool) (x : Bit) :
    ‖splitA.A i (probe.A balanced x)‖^2 + ‖splitB.A i (input probe p x)‖^2 =
    ((if i then 0 else (1:ℝ)/3) + (if i=p then 2/3 else 0))*‖x‖^2 := by
  have e : input probe p x = both (amp (1/3) x) (sgn p (amp (1/3) x)) := by
    change both (amp (1/3) x) (sgn p (amp (1/2) (amp (2/3) x))) = _
    rw [arm]
  have a : probe.A balanced x = both (amp (1/3) x) 0 := by rw [← arm];rfl
  rw [e,a]
  have b (v : Bit) : ‖amp (1/2) (v+v)‖^2 = 2*‖v‖^2 := by
    rw [amp_sq (by norm_num),← two_smul ℝ v,norm_smul,mul_pow,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)];ring
  have t : splitA.A i (both (amp (1/3) x) 0) = if i then 0 else amp (1/3) x := by cases i <;> rfl
  rw [t]
  change _ + ‖amp (1/2) (amp (1/3) x + sgn i (sgn p (amp (1/3) x)))‖^2 = _
  cases p <;> cases i <;>
    simp only [sgn,if_true,Bool.false_eq_true,if_false,neg_neg,add_neg_cancel,
      b,amp_sq (by norm_num : (0:ℝ) ≤ 1/3),norm_zero,
      show amp (1/2) (0:Bit) = 0 by simp [amp]] <;> norm_num <;> ring

/-- A positive hit is conclusive. Other outcomes leave the flag unchanged. -/
def cost (seen : Bool) (n : ℕ) (p : Bool) :=
  if seen then (if p then (0:ℝ) else 1) else if p then ((1:ℝ)/3)^n else 0

lemma one_more (seen p : Bool) (n : ℕ) (x : Bit) :
    run probe splitA splitB p (fun i v => cost (seen || i) n p * ‖v‖^2) x =
      cost seen (n+1) p * ‖x‖^2 := by
  rw [run,Fintype.sum_bool,← mul_add,← mul_add, response,response]
  cases seen <;> cases p <;> simp [cost,pow_succ] <;> ring

lemma blind (a r : ℝ) (v : Bit) : noise r (fun x => a*‖x‖^2) v = a*‖v‖^2 := by
  have e : ‖flip v‖^2 = ‖v‖^2 := by rw [flip,both_norm,norm_neg,WithLp.prod_norm_sq_eq_of_L2 v]
  rw [noise,e];ring

theorem repeatTest (r : ℝ) (n : ℕ) (seen : Bool) :
    Test r (n+1) (fun p x => cost seen (n+1) p * ‖x‖^2) := by
  induction n generalizing seen with
  | zero =>
    have e : (fun p x => cost seen 1 p * ‖x‖^2) =
        (fun p => run probe splitA splitB p (fun i => loss (seen || i) p)) := by
      funext p x
      rw [← one_more seen p 0 x]
      have k (i : Bool) : (fun v => cost (seen || i) 0 p * ‖v‖^2) = loss (seen || i) p := by
        funext v;cases (seen || i) <;> cases p <;> simp [cost,loss]
      rw [show (fun i v => cost (seen || i) 0 p * ‖v‖^2) = (fun i => loss (seen || i) p) from funext k]
    rw [e];exact .last probe splitA splitB (fun i => seen || i)
  | succ n ih =>
    have e := Test.step probe splitA splitB (f:=fun i p x => cost (seen || i) (n+1) p * ‖x‖^2)
      (fun i => ih (seen || i))
    have k (p i : Bool) : noise r (fun v => cost (seen || i) (n+1) p * ‖v‖^2) =
        fun v => cost (seen || i) (n+1) p * ‖v‖^2 := funext (blind _ _)
    simp only [k] at e
    convert e using 1
    exact funext fun p => funext fun x => (one_more seen p (n+1) x).symm

def risks (r : ℝ) (n : ℕ) := {e : ℝ | ∃ f, Test r n f ∧ ∃ x : Bit, ‖x‖=1 ∧ e=(f true x+f false x)/2}

theorem exponential {r : ℝ} (hr : r ∈ Icc (0:ℝ) (1/2)) (n : ℕ) :
    (2*r)^n*(1/9^(n+1)/4) ≤ sInf (risks r (n+1)) ∧
    sInf (risks r (n+1)) ≤ (1/3)^(n+1)/2 := by
  have up : (1/3:ℝ)^(n+1)/2 ∈ risks r (n+1) :=
    ⟨_,repeatTest r n false,ket true,ket_norm true,by simp [cost,ket_norm]⟩
  have lo : ∀ a ∈ risks r (n+1), (2*r)^n*(1/9^(n+1)/4) ≤ a := by
    rintro a ⟨f,t,x,hx,rfl⟩;exact t.floor hr x hx
  exact ⟨le_csInf ⟨_,up⟩ lo,csInf_le ⟨_,lo⟩ up⟩

end Quantum.Spin.Phase

end
