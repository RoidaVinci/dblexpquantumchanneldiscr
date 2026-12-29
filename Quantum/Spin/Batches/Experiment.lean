import Quantum.Spin.Tensor.Overlap
import Quantum.Spin.Batches.Instruments
import Quantum.Spin.Records.LastSign

/-! # Optimal readout and the operational batch law -/

/-! ## Abstain -/

noncomputable section
open Real Set Finset
namespace Quantum.Spin.Batch.Lab
variable {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]

structure Reading (H G : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] where
  yes : H →ₗ[ℂ] G
  no : H →ₗ[ℂ] G
  unknown : H →ₗ[ℂ] G
  total : ∀ z, ‖yes z‖^2 + ‖no z‖^2 + ‖unknown z‖^2 = ‖z‖^2

def Reading.certain (R : Reading H G) (x y : H) := R.no (x+y) = 0 ∧ R.yes (x-y) = 0
def Reading.cost (R : Reading H G) (x y : H) := ‖R.unknown x‖^2+‖R.unknown y‖^2

theorem Reading.average (R : Reading H G) (x y : H) :
    R.cost x y = (‖R.unknown (x+y)‖^2+‖R.unknown (x-y)‖^2)/2 := by
  rw [cost,map_add,map_sub,@norm_add_sq ℂ,@norm_sub_sq ℂ];ring

theorem Reading.bound {R : Reading H G} {x y : H} (h : R.certain x y) :
    |‖x‖^2-‖y‖^2| ≤ R.cost x y := by
  have a : R.yes x = R.yes y := sub_eq_zero.mp ((R.yes.map_sub x y).symm.trans h.2)
  have b : R.no x = -R.no y := eq_neg_of_add_eq_zero_left ((R.no.map_add x y).symm.trans h.1)
  rw [← R.total x,← R.total y,a,b,norm_neg,cost]
  exact abs_le.mpr ⟨by linarith [sq_nonneg ‖R.unknown x‖],by linarith [sq_nonneg ‖R.unknown y‖]⟩

theorem Reading.guess {R : Reading H G} {x y : H} (h : R.certain x y) :
    (√(‖x‖^2)-√(‖y‖^2))^2 ≤ R.cost x y := by
  rw [sqrt_sq (norm_nonneg _),sqrt_sq (norm_nonneg _)]
  apply le_trans _ (Reading.bound h)
  rcases le_total ‖x‖ ‖y‖ with l|l
  · apply le_trans _ (neg_le_abs _);nlinarith [norm_nonneg x]
  · apply le_trans _ (le_abs_self _);nlinarith [norm_nonneg y]

def read (a b : ℝ) (h : a^2+b^2=1) : Reading Bit ℂ where
  yes := { toFun z := amp (1/2) ((a:ℂ)*z.fst+z.snd)
           map_add' := by intros;simp [amp,mul_add];ring
           map_smul' := by intros;simp [amp];ring }
  no := { toFun z := amp (1/2) ((a:ℂ)*z.fst-z.snd)
          map_add' := by intros;simp [amp,mul_add];ring
          map_smul' := by intros;simp [amp];ring }
  unknown := { toFun z := (b:ℂ)*z.fst
               map_add' := by intros;simp [mul_add]
               map_smul' := by intros;simp;ring }
  total z := by
    change ‖amp (1/2) ((a:ℂ)*z.fst+z.snd)‖^2 + ‖amp (1/2) ((a:ℂ)*z.fst-z.snd)‖^2 +
      ‖(b:ℂ)*z.fst‖^2 = _
    rw [amp_sq (by norm_num),amp_sq (by norm_num),@norm_add_sq ℂ,@norm_sub_sq ℂ,
      WithLp.prod_norm_sq_eq_of_L2 z]
    simp only [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    linear_combination ‖z.fst‖^2*h

theorem optimal_read {p m : ℝ} (hm : 0 ≤ m) (hp : m ≤ p) :
    ∃ R : Reading Bit ℂ, R.certain (front p) (Spin.back m) ∧ R.cost (front p) (Spin.back m) = p-m := by
  obtain ⟨a,b,h,u,v⟩ := splitWeights hm (sub_nonneg.mpr hp) (show m+(p-m)=p by ring)
  have a1 : (a:ℂ)*↑(√p)=↑(√m) := by exact_mod_cast u
  have b1 : (b:ℂ)*↑(√p)=↑(√(p-m)) := by exact_mod_cast v
  refine ⟨read a b h,?_,?_⟩
  · simp [Reading.certain,read,front,Spin.back,both,a1,amp]
  · simp [Reading.cost,read,front,Spin.back,both,b1,sq_abs,Real.sq_sqrt (sub_nonneg.mpr hp)]

end Quantum.Spin.Batch.Lab

end

/-! ## Instrument -/

noncomputable section
open Real Set Finset MeasureTheory Quantum.Spin.Batch.Tensor
namespace Quantum.Spin.Batch.Lab
variable {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] {b : ℕ}

abbrev Reg (b : ℕ) (G : Type) := PiLp 2 (fun _ : Word b => G)
def vec (x : Word b → G) : Reg b G := WithLp.toLp 2 x
omit [InnerProductSpace ℂ G] in
lemma vec_sq (x : Word b → G) : ‖vec x‖^2 = ∑ w, ‖x w‖^2 := PiLp.norm_sq_eq_of_L2 _ (vec x)

def lout (x y : Word b → G) (j : Result b) := vec fun w =>
  (1/2:ℂ) • (plus w j (x w) (y w) + minus w j (x w) (y w))
def rout (x y : Word b → G) (j : Result b) := vec fun w =>
  (1/2:ℂ) • (plus w j (x w) (y w) - minus w j (x w) (y w))

/-- States are the two half-amplitudes. `true` scores mean abstention,
`false` scores the sum of the two errors. A fair guess on abstention has
the same numeric cost in the latter convention. -/
inductive Experiment : Bool → (List ℕ → Prop) → {H : Type} → [NormedAddCommGroup H] →
    [InnerProductSpace ℂ H] → H → H → ℝ → Prop
  | final {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [NormedAddCommGroup G] [InnerProductSpace ℂ G] {allowed : List ℕ → Prop} {x y : H}
      (ok : allowed []) (M : H →ₗᵢ[ℂ] Double G) : Experiment false allowed x y (readError M x y)
  | decide {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [NormedAddCommGroup G] [InnerProductSpace ℂ G] {sure : Bool} {allowed : List ℕ → Prop}
      {x y : H} (ok : allowed []) (R : Reading H G) (h : R.certain x y) :
      Experiment sure allowed x y (R.cost x y)
  | move {H G K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [NormedAddCommGroup G] [InnerProductSpace ℂ G] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
      {sure : Bool} {allowed : List ℕ → Prop} {x y : H} {u v : G} {e : ℝ}
      (U : H →ₗᵢ[ℂ] K) (V : G →ₗᵢ[ℂ] K) (a : U x = V u) (b : U y = V v)
      (child : Experiment sure allowed u v e) : Experiment sure allowed x y e
  | fork {H G K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [NormedAddCommGroup G] [InnerProductSpace ℂ G] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
      {sure : Bool} {allowed : List ℕ → Prop} {x y : H} {a b : ℝ}
      (U : H →ₗᵢ[ℂ] WithLp 2 (G × K))
      (l : Experiment sure allowed (U x).fst (U y).fst a)
      (r : Experiment sure allowed (U x).snd (U y).snd b) : Experiment sure allowed x y (a+b)
  | recorded {H G Ω : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [NormedAddCommGroup G] [InnerProductSpace ℂ G] [MeasurableSpace Ω]
      {sure : Bool} {allowed : List ℕ → Prop} {x y : H} {c : Ω → ℝ}
      (μ : Measure Ω) (T : Ω → H →ₗ[ℂ] G) (S : Set Ω) (ne : S.Nonempty)
      (good : ∀ᵐ j ∂μ, j ∈ S) (mass : ∀ z, Integrable (fun j => ‖T j z‖^2) μ)
      (norm : ∀ z, ∫ j, ‖T j z‖^2 ∂μ = ‖z‖^2) (hc : Integrable c μ)
      (child : ∀ j ∈ S, Experiment sure allowed (T j x) (T j y) (c j)) :
      Experiment sure allowed x y (∫ j, c j ∂μ)
  | batch {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G] {b : ℕ}
      {sure : Bool} {allowed : List ℕ → Prop} (x y : Word b → G) {e : Result b → ℝ}
      (child : ∀ j, Experiment sure (fun s => allowed (b::s)) (lout x y j) (rout x y j) (e j)) :
      Experiment sure allowed (vec x) (vec y) (∑ j, e j)

variable {sure : Bool} {allowed : List ℕ → Prop} {x y : H} {e : ℝ}

theorem Experiment.reduce (h : Experiment sure allowed x y e) :
    (sure = true → Test base allowed (‖x‖^2) (‖y‖^2) e) ∧
    (sure = false → Errors allowed (‖x‖^2) (‖y‖^2) e) := by
  induction h with
  | final ok M => exact ⟨by simp,fun _ => .stop ok (sq_nonneg _) (sq_nonneg _) (read_lower M _ _)⟩
  | decide ok R h =>
    refine ⟨fun _ => .stop ok (sq_nonneg _) ((abs_nonneg _).trans (Reading.bound h)) ?_,
      fun _ => .stop ok (sq_nonneg _) (sq_nonneg _) (Reading.guess h)⟩
    simpa only [base,one_mul] using (le_abs_self _).trans (Reading.bound h)
  | @move H G K _ _ _ _ _ _ _ _ x y u v e U V a b _ ih =>
    rw [← U.norm_map x,← U.norm_map y,a,b,V.norm_map,V.norm_map];exact ih
  | @fork H G K _ _ _ _ _ _ _ _ x y a b U _ _ ih jh =>
    rw [← U.norm_map x,← U.norm_map y,WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2 (U y)]
    exact ⟨fun z => .sum (ih.1 z) (jh.1 z),fun z => .sum (ih.2 z) (jh.2 z)⟩
  | @recorded H G Ω _ _ _ _ _ sure allowed x y c μ T S ne good mass norm hc _ ih =>
    rw [← norm x,← norm y]
    constructor
    · intro z
      exact integrate (Test base allowed) (fun l r => .sum l r) (fun h hr => h.rescale hr)
        (mass x) (mass y) hc good ne (fun i hi => (ih i hi).1 z)
    · intro z
      exact integrate (Errors allowed) (fun l r => .sum l r) (fun h hr => h.rescale hr)
        (mass x) (mass y) hc good ne (fun i hi => (ih i hi).2 z)
  | batch x y _ ih =>
    rw [vec_sq,vec_sq]
    simp only [lout,rout,vec_sq] at ih
    exact ⟨fun z => .call (block x y) (fun j => (ih j).1 z),
      fun z => .call (block x y) (fun j => (ih j).2 z)⟩

end Quantum.Spin.Batch.Lab

end

/-! ## Batch Witness -/

noncomputable section
open Real Set Finset Quantum.Spin.Batch.Tensor
namespace Quantum.Spin.Batch.Lab
variable {s : List ℕ} {p m e : ℝ} {allowed : List ℕ → Prop}

theorem realize (sure : Bool) (h : Plan s p m e) (ok : allowed s) :
    Experiment sure allowed (front p) (Spin.back m) e := by
  induction h generalizing allowed with
  | terminal hm hp =>
    obtain ⟨R,c,q⟩ := optimal_read hm hp
    rw [← q];exact .decide ok R c
  | @call b s x y h e child ih =>
    let L : Vector b →ₗᵢ[ℂ] Space b := Circuit.padL
    let R : Bit →ₗᵢ[ℂ] Space b := Circuit.padR
    have run (j : Result b) : Experiment sure (fun t => allowed (b::t)) (lout x y j) (rout x y j) (e j) := by
      obtain ⟨W,a,d⟩ := compress h j
      exact .move (W.comp L) R a d (ih j ok)
    obtain ⟨U,a,d⟩ := (qubit h rfl rfl).1
    exact .move (U.comp R) L a d (.batch x y run)

def costs (sure : Bool) (allowed : List ℕ → Prop) :=
  {e : ℝ | Experiment sure allowed (front 1) (0 : Bit) (if sure then e else 2*e)}

lemma candidate (sure : Bool) (ok : allowed s) (good : ∀ i ∈ s, 1 ≤ i) :
    (if sure then 1/(schedule s).w else (1/(schedule s).w)/2) ∈ costs sure allowed := by
  have h := realize sure (build (p:=1) (m:=0) s good le_rfl (by simp)) ok
  have z : Spin.back 0 = 0 := by apply WithLp.ofLp_injective 2; simp [Spin.back,both]
  rw [z,sub_zero] at h
  cases sure with
  | true => exact h
  | false =>
    change Experiment false allowed (front 1) 0 (2*((1/(schedule s).w)/2))
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)];exact h

lemma norm_one : ‖front 1‖^2=1 := front_sq zero_le_one

theorem exact {n : ℕ} (budget : ∀ t, allowed t → valid n t) (ok : allowed s)
    (best : ∀ t, allowed t → (schedule t).w ≤ (schedule s).w) :
    IsLeast (costs true allowed) (1/(schedule s).w) := by
  refine ⟨candidate true ok (budget s ok).2,?_⟩
  intro e he
  have h := (Experiment.reduce (sure:=true) he).1 rfl
  simp only [norm_one,norm_zero,zero_pow (by decide : 2 ≠ 0),if_true] at h
  obtain ⟨t,g,q⟩ := h.abstention
  exact (one_div_le_one_div_of_le (lt_of_lt_of_le zero_lt_one (schedule t).ge) (best _ g)).trans q

theorem interval {n : ℕ} (budget : ∀ t, allowed t → valid n t) (ok : allowed s)
    (best : ∀ t, allowed t → (schedule t).w ≤ (schedule s).w) :
    sInf (costs false allowed) ∈ Icc ((1/(schedule s).w)/2^(n+4)) ((1/(schedule s).w)/2) := by
  have hi : (1/(schedule s).w)/2 ∈ costs false allowed := candidate false ok (budget s ok).2
  have lo : (1/(schedule s).w)/2^(n+4) ∈ lowerBounds (costs false allowed) := by
    intro e he
    have h := (Experiment.reduce (sure:=false) he).2 rfl
    simp only [norm_one,norm_zero,zero_pow (by decide : 2 ≠ 0),Bool.false_eq_true,if_false] at h
    obtain ⟨t,g,q⟩ := h.comparison budget
    have a := one_div_le_one_div_of_le (lt_of_lt_of_le zero_lt_one (schedule t).ge) (best _ g)
    exact (div_le_div_of_nonneg_right a (by positivity : (0:ℝ) ≤ 2^(n+4))).trans (by linarith only [q])
  exact ⟨le_csInf ⟨_,hi⟩ lo,csInf_le ⟨_,lo⟩ hi⟩

theorem fixed (s : List ℕ) (good : ∀ i ∈ s, 1 ≤ i) :
    IsLeast (costs true (· = s)) (1/(schedule s).w) ∧
    sInf (costs false (· = s)) ∈ Icc ((1/(schedule s).w)/2^(s.sum+4)) ((1/(schedule s).w)/2) := by
  have a : ∀ t, t = s → valid s.sum t := by rintro _ rfl;exact ⟨rfl,good⟩
  have z : ∀ t, t = s → (schedule t).w ≤ (schedule s).w := by rintro _ rfl;exact le_rfl
  exact ⟨Lab.exact a rfl z,interval a rfl z⟩

theorem batch_law {n k : ℕ} (hk : 2 ≤ k) (hn : k ≤ n) (sure : Bool) :
    let R := sInf (costs sure (budget n k))
    0 < R ∧ |-Real.log R - lead n k| ≤ constant k * scale n k := by
  obtain ⟨s,ok,best⟩ := best_schedule (by omega) hn
  have pw := lt_of_lt_of_le zero_lt_one (schedule s).ge
  dsimp only
  cases sure with
  | true =>
    rw [(Lab.exact (n:=n) (fun _ h => h.1) ok best).csInf_eq]
    exact log_interval hk hn ok best (div_le_self (by positivity) (one_le_pow₀ (by norm_num))) le_rfl
  | false =>
    have a := interval (n:=n) (fun _ h => h.1) ok best
    exact log_interval hk hn ok best a.1 (a.2.trans (div_le_self (by positivity) (by norm_num)))

end Quantum.Spin.Batch.Lab

end
