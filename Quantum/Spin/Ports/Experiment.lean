import Quantum.Spin.Detector.SpinGates
import Quantum.Spin.Records.FourOutcomes

/-! # Two physical ports and the optimal error -/

noncomputable section
open Real Finset
namespace Quantum.Spin.Ports
variable {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] {n : ℕ}

/-- A joint preparation in the four columns of the spin gate. -/
structure Probe (H G : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] where
  c : H →ₗ[ℂ] G
  b : H →ₗ[ℂ] G
  a : H →ₗ[ℂ] G
  s : H →ₗ[ℂ] G
  mass : ∀ x, ‖c x‖^2 + ‖b x‖^2 + ‖a x‖^2 + ‖s x‖^2 = ‖x‖^2

def pair (U V : H →ₗ[ℂ] G) : H →ₗ[ℂ] Double G where
  toFun x := both (U x) (V x)
  map_add' := by intros; apply WithLp.ofLp_injective 2; simp [both]
  map_smul' := by intros; apply WithLp.ofLp_injective 2; simp [both]

def reduce (T : Probe H G) : Prep H (Double G) where
  c := pair T.c T.s
  b := pair T.b 0
  a := pair T.a 0
  mass x := by simp [pair]; linarith only [T.mass x]

def embed (T : Prep H G) : Probe H G := ⟨T.c,T.b,T.a,0,by intro x; simp [T.mass]⟩

def index (p l j : Bool) : Fin 4 := if l then (if j then 0 else 3) else if j = p then 1 else 2

def gate (coin : Bool) := if coin then Gates.ih * (Gates.rot * (Gates.cnot * Gates.hz))
  else Gates.ih * (Gates.swap * (Gates.rot * (Gates.cnot * Gates.hz)))

/-- The minus sign on the fourth row is a fixed outcome phase. -/
def output (T : Probe H G) (p l j coin : Bool) (x : H) :=
  let r := gate coin (index p l j)
  sgn (!l || j) ((r 0 : ℂ) • T.c x + (r 1 : ℂ) • T.b x + (r 2 : ℂ) • T.a x + (r 3 : ℂ) • T.s x)

lemma halfRoot : √(1/2) = Gates.h := by
  rw [← Gates.hs,Real.sqrt_sq (show 0 ≤ Gates.h by unfold Gates.h; positivity)]

lemma twice (x : G) : amp (1/2) (amp (1/2) x) = ((1/2:ℝ):ℂ) • x := by
  rw [amp,amp,smul_smul,← Complex.ofReal_mul,← sq,Real.sq_sqrt (by norm_num)]

set_option maxHeartbeats 1200000 in
theorem matrix (T : Probe H G) (p l j coin : Bool) (x : H) :
    output T p l j coin x = (row balanced (reduce T) p l j x).fst +
      sgn coin (sgn (!l) (row balanced (reduce T) p l j x).snd) := by
  have h : (Gates.h : ℂ) * Gates.h = 1/2 := by
    rw [← Complex.ofReal_mul,← sq,Gates.hs];norm_num
  simp only [row,balanced,amp,halfRoot]
  cases p <;> cases l <;> cases j <;> cases coin <;>
    simp [output,gate,Gates.raw.1,Gates.raw.2,index,Gates.detector,reduce,
      pair,both,sgn,smul_add,smul_smul,h,-Complex.coe_smul,-one_div,neg_div] <;> abel

lemma triplet (T : Prep H G) (p l j coin : Bool) (x : H) :
    output (embed T) p l j coin x = row balanced T p l j x := by
  rw [matrix]
  cases l <;> cases p <;> cases j <;> cases coin <;>
    simp [reduce,embed,pair,both,sgn,amp,row]

def twiceMap (U : H →ₗ[ℂ] G) : Double H →ₗ[ℂ] Double G where
  toFun x := both (U x.fst) (U x.snd)
  map_add' := by intros; apply WithLp.ofLp_injective 2; simp [both]
  map_smul' := by intros; apply WithLp.ofLp_injective 2; simp [both]

def paired (T : Prep H G) : Prep (Double H) (Double G) where
  c := twiceMap T.c
  b := twiceMap T.b
  a := twiceMap T.a
  mass x := by
    rw [WithLp.prod_norm_sq_eq_of_L2 x]
    simp only [twiceMap,LinearMap.coe_mk,AddHom.coe_mk,both_norm]
    linarith only [T.mass x.fst,T.mass x.snd]

def pairedRead (M : H →ₗᵢ[ℂ] Double G) : Double H →ₗᵢ[ℂ] Double (Double G) where
  toFun x := both (both (M x.fst).fst (M x.snd).fst) (both (M x.fst).snd (M x.snd).snd)
  map_add' := by intros; apply WithLp.ofLp_injective 2; simp [both]; constructor <;> rfl
  map_smul' := by intros; apply WithLp.ofLp_injective 2; simp [both]; constructor <;> rfl
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖both (both (M x.fst).fst (M x.snd).fst) (both (M x.fst).snd (M x.snd).snd)‖^2 = _
    simp only [both_norm]
    rw [add_add_add_comm,← WithLp.prod_norm_sq_eq_of_L2 (M x.fst),
      ← WithLp.prod_norm_sq_eq_of_L2 (M x.snd),M.norm_map,M.norm_map,WithLp.prod_norm_sq_eq_of_L2 x]

def inert : {H : Type} → [NormedAddCommGroup H] → [InnerProductSpace ℂ H] →
    {n : ℕ} → Raw balanced H n → Raw balanced (Double H) n
  | _,_,_,_,@Raw.read _ _ _ _ _ _ _ M => .read (pairedRead M)
  | _,_,_,_,@Raw.call _ _ _ _ _ _ _ _ T F => .call (paired T) (fun l j => inert (F l j))

lemma sum_inert (C : Raw balanced H n) (p : Bool) (x : Double H) :
    (inert C).wrong p x = C.wrong p x.fst + C.wrong p x.snd := by
  induction C with
  | read M => cases p <;> simp [inert,Raw.wrong,Circuit.fail,pairedRead] <;> exact both_norm _ _
  | call T F ih =>
    simp only [inert,Raw.wrong,ih,← sum_add_distrib]
    apply sum_congr rfl; intro l _; apply sum_congr rfl; intro j _
    cases p <;> cases l <;> cases j <;> simp [row,paired,twiceMap,sgn,amp,both]

lemma quad (C : Raw balanced H n) (p : Bool) (x y : H) :
    C.wrong p (x+y) + C.wrong p (x-y) = 2*C.wrong p x + 2*C.wrong p y := by
  induction C with
  | read M =>
    cases p <;> simp [Raw.wrong,Circuit.fail,@norm_add_sq ℂ,@norm_sub_sq ℂ] <;> ring
  | call T F ih =>
    simp only [Raw.wrong,mul_sum,← sum_add_distrib]
    apply sum_congr rfl; intro l _; apply sum_congr rfl; intro j _
    rw [← ih]
    congr 2 <;> cases p <;> cases l <;> cases j <;>
      simp [row,sgn,amp,smul_add,smul_sub] <;> abel

theorem average (T : Probe H G) (C : Raw balanced G n) (p l j : Bool) (x : H) :
    (C.wrong p (output T p l j true x) + C.wrong p (output T p l j false x))/2 =
    (inert C).wrong p (row balanced (reduce T) p l j x) := by
  rw [matrix,matrix,sum_inert]
  rw [show ∀ u : G, sgn true u = u from fun _ => rfl,
    show ∀ u : G, sgn false u = -u from fun _ => rfl,← sub_eq_add_neg]
  rw [quad,Raw.signed];ring

/-- The controller observes both reported bits. The port coin remains private. -/
inductive Experiment : (H : Type) → [NormedAddCommGroup H] → [InnerProductSpace ℂ H] →
    ℕ → (Bool → H → ℝ) → Prop where
  | read {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [NormedAddCommGroup G] [InnerProductSpace ℂ G] (M : H →ₗᵢ[ℂ] Double G) :
    Experiment H 0 (Circuit.fail M)
  | call {n : ℕ} {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [NormedAddCommGroup G] [InnerProductSpace ℂ G] (T : Probe H G)
      {f : Bool → Bool → Bool → G → ℝ} (children : ∀ l j, Experiment G n (f l j)) :
    Experiment H (n+1) (fun p x => ∑ l, ∑ j,
      (f l j p (output T p l j true x) + f l j p (output T p l j false x))/2)

theorem equivalence (f : Bool → H → ℝ) : Experiment H n f ↔
    ∃ C : Raw balanced H n, ∀ p x, f p x = C.wrong p x := by
  constructor
  · intro e
    induction e with
    | read M => exact ⟨.read M,fun _ _ => rfl⟩
    | call T children ih =>
      choose C h using ih
      refine ⟨.call (reduce T) (fun l j => inert (C l j)),?_⟩
      intro p x
      simp only [Raw.wrong,h,average]
  · rintro ⟨C,h⟩
    rw [show f = (fun p x => C.wrong p x) from funext fun p => funext (h p)]
    clear h f
    induction C with
    | read M => exact .read M
    | call T F ih =>
      have e := Experiment.call (embed T) ih
      simpa only [triplet,Raw.wrong,add_self_div_two] using e

theorem optimum (n : ℕ) :
    (∃ f, Experiment Bit n f ∧ (f true (front 1) + f false (front 1))/2 = Circuit.optimum balanced n) ∧
    ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (f : Bool → H → ℝ),
      Experiment H n f → ∀ x, ‖x‖=1 → Circuit.optimum balanced n ≤ (f true x + f false x)/2 := by
  obtain ⟨⟨C,h⟩,lo⟩ := Raw.physical_minimum balanced n
  refine ⟨⟨fun p x => (Raw.compile C).wrong p x,
    (equivalence _).mpr ⟨Raw.compile C,fun _ _ => rfl⟩,?_⟩,?_⟩
  · simpa only [Raw.error,add_zero,sub_zero] using h
  · intro H _ _ f e x hx
    obtain ⟨R,g⟩ := (equivalence _).mp e
    simpa only [g,Raw.error,add_zero,sub_zero] using lo R x hx

end Quantum.Spin.Ports
