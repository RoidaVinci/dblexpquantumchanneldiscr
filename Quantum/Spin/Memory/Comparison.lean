import Quantum.Spin.Memory.MeasuredFeedback
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! # Capacity ordering and the classical benchmark -/

/-! ## Phase Comparison -/

noncomputable section
open Real Set MeasureTheory Quantum.Individual Quantum.Spin.RecordSpace
namespace Quantum.Spin.Phase.Measured
variable {I G : Type} [Fintype I] [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  {r : ℝ} {n : ℕ} {f : Bool → Bit → ℝ}

def counting [MeasurableSpace I] [MeasurableSingletonClass I] (M : Channel I G Bit) :
    Density (Measure.count : Measure I) G Bit where
  A := M.A
  measurable x := (integrable_count_iff.mpr (hasSum_fintype _).summable :
    Integrable (fun i => M.A i x) Measure.count).aestronglyMeasurable
  mass x := integrable_count_iff.mpr (hasSum_fintype _).summable
  total x := by rw [integral_count];exact M.total x

theorem discrete (T : Prep Bit G) (A B : Channel I (Double G) Bit) {h : I → Bool → Bit → ℝ}
    (child : ∀ i, Tree r n (h i)) :
    Tree r (n+1) (fun p => run T A B p (fun i => pass r n (h i p))) := by
  let _ : MeasurableSpace I := ⊤
  let _ : MeasurableSingletonClass I := ⟨fun _ => trivial⟩
  have a := Tree.step (r:=r) Measure.count T (counting A) (counting B) (f:=h) Set.univ
    (Filter.Eventually.of_forall fun _ => trivial) (fun i _ => child i)
    (fun _ _ => integrable_count_iff.mpr (hasSum_fintype _).summable)
  simp only [integral_count] at a
  exact a

theorem include_finite (h : Test r n f) : Tree r n f := by
  induction h with
  | last T A B g => exact discrete T A B (fun i => Tree.guess (r:=r) (g i))
  | step T A B child ih => exact discrete T A B ih

def risks (r : ℝ) (n : ℕ) := {e : ℝ | ∃ f, Tree r n f ∧ ∃ x : Bit, ‖x‖=1 ∧ e=(f true x+f false x)/2}

theorem exponential (hr : r ∈ Icc (0:ℝ) (1/2)) (n : ℕ) :
    (2*r)^n*(1/9^(n+1)/4) ≤ sInf (risks r (n+1)) ∧
    sInf (risks r (n+1)) ≤ (1/3)^(n+1)/2 := by
  have up : (1/3:ℝ)^(n+1)/2 ∈ risks r (n+1) :=
    ⟨_,include_finite (repeatTest r n false),ket true,ket_norm true,by simp [cost,ket_norm]⟩
  have lo : ∀ a ∈ risks r (n+1), (2*r)^n*(1/9^(n+1)/4) ≤ a := by
    rintro a ⟨f,t,x,hx,rfl⟩;exact t.floor hr x hx
  exact ⟨le_csInf ⟨_,up⟩ lo,csInf_le ⟨_,lo⟩ up⟩

open Quantum.Individual.Examples Quantum.QutritDevice Quantum.Capacity Quantum.Spin.Coding in
theorem capacity_reversal {ε : ℝ} (he : 0 < ε) :
    quantumCapacity (kernel (symmetricMemory 1)) = 0 ∧
    (∃ (v : ℕ → ℝ) (L : ℝ), (∀ n, v n ∈ FixedSymmetric.risks QutritDevice.plus QutritDevice.minus 1 n) ∧
      0 < L ∧ Rate v 2 L ∧ Rate (Physical.optimum QutritDevice.plus QutritDevice.minus 2) 2 L) ∧
    ∃ p ∈ Ioo (0:ℝ) (1/2), channel (Coding.phase p) ∧ channel (Coding.padded p) ∧
      1-ε < quantumCapacity (Coding.phase p) / log 2 ∧ 1-ε < quantumCapacity (Coding.padded p) / log 2 ∧
      ∀ n : ℕ, (2*p)^n*(1/9^(n+1)/4) ≤ sInf (risks p (n+1)) ∧
        sInf (risks p (n+1)) ≤ (1/3)^(n+1)/2 := by
  obtain ⟨p,hp,u,v,h,k,_⟩ := Coding.near_perfect he
  exact ⟨Record.symmetric_pair.1, Record.symmetric_pair.2,p,hp,u,v,h,k,exponential ⟨hp.1.le,hp.2.le⟩⟩

end Quantum.Spin.Phase.Measured

end

/-! ## Phase Classical -/

noncomputable section
open Real Set Finset MeasureTheory Quantum.Individual Quantum.Spin.RecordSpace
namespace Quantum.Spin.Phase.Measured

def fraction := 1-√(1/2)
lemma fraction_pos : 0 ≤ fraction := sub_nonneg.mpr (Real.sqrt_le_one.mpr (by norm_num))
def minority (u v w : ℝ) := u+v+w-√(1/2)*(v+2*w)

lemma minority_le (u : ℝ) (x y : ℂ) : minority u (‖x‖^2) (‖y‖^2) ≤
    min (u+‖x+y‖^2) (u+‖x-y‖^2) := by
  apply le_trans _ (Record.lower_min u)
  unfold minority
  refine sub_le_sub le_rfl ?_
  have b := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2)
  apply (sq_le_sq₀ (by unfold Record.root;positivity) (by positivity)).mp
  rw [mul_pow,mul_pow,b,Record.root,Real.sq_sqrt (by positivity)]
  nlinarith only [sq_nonneg (‖x‖^2-2*‖y‖^2)]

variable {n : ℕ} {f : Bool → Bit → ℝ}
def ClassicalBound (n : ℕ) (f : Bool → Bit → ℝ) :=
  ∀ x : Bit, ‖x‖=1 → fraction^n ≤ f true x + f false x

lemma minority_local (h : Tree (1/2) n f) (ih : ClassicalBound n f) (u v w : Bit) :
    fraction^n * minority (‖u‖^2) (‖v‖^2) (‖w‖^2) ≤
      (pass (1/2) n (f true) u + pass (1/2) n (f true) (v+w)) +
      (pass (1/2) n (f false) u + pass (1/2) n (f false) (v-w)) := by
  have hr : (1:ℝ)/2 ∈ Icc (0:ℝ) (1/2) := by constructor <;> norm_num
  have b (j : Bool) : fraction^n * minority (‖coeff j u‖^2) (‖coeff j v‖^2) (‖coeff j w‖^2) ≤
      (‖coeff j u‖^2+‖coeff j (v+w)‖^2)*f true (ket j) + (‖coeff j u‖^2+‖coeff j (v-w)‖^2)*f false (ket j) := by
    rw [map_add,map_sub]
    have z := minority_le (‖coeff j u‖^2) (coeff j v) (coeff j w)
    rw [mul_comm]
    refine le_trans (mul_le_mul_of_nonneg_right z (pow_nonneg fraction_pos n)) ?_
    refine le_trans (mul_le_mul_of_nonneg_left (ih (ket j) (ket_norm j)) (le_min (by positivity) (by positivity))) ?_
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) ((h.quadratic hr true).1 _))
      (mul_le_mul_of_nonneg_right (min_le_right _ _) ((h.quadratic hr false).1 _))
  have H := sum_le_sum (s:=univ) fun j _ => b j
  simp only [minority,add_mul,← mul_sum,sum_sub_distrib,sum_add_distrib,masses] at H
  refine le_trans ?_ (add_le_add (add_le_add (pass_lower h hr true u) (pass_lower h hr true (v+w)))
    (add_le_add (pass_lower h hr false u) (pass_lower h hr false (v-w))))
  have e : factor (1/2) n = 1 := by unfold factor;split <;> norm_num
  rw [e];simp only [one_mul,classical,minority];linarith only [H]

lemma mass_floor {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (T : Prep Bit G) (x : Bit) (hx : ‖x‖=1) :
    fraction ≤ minority (‖left T x‖^2) (‖first T x‖^2) (‖second T x‖^2) := by
  have s := T.mass x
  rw [hx,one_pow] at s
  change fraction ≤ minority (‖T.A balanced x‖^2) _ _
  rw [Prep.A_sq]
  simp only [first,second,both_norm,norm_zero,zero_pow (by decide : 2 ≠ 0),balanced,
    amp_sq (by norm_num : 0 ≤ (1:ℝ)/2),fraction,minority]
  have h : ‖T.b x‖^2+‖T.c x‖^2 ≤ 1 := by linarith [sq_nonneg ‖T.a x‖]
  linarith only [s,mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg (1/2))]

theorem Tree.classical (h : Tree (1/2) n f) : ClassicalBound n f := by
  induction h with
  | guess g => intro x hx; cases g <;> simp [loss,hx]
  | @step Ω G _ _ _ n μ T A B h S good child finite ih =>
    intro x hx
    have u := A.mass (left T x)
    have v := B.mass (first T x)
    have w := B.mass (second T x)
    have q := ((((u.add v).add w).sub ((v.add (w.const_mul 2)).const_mul (√(1/2)))).const_mul (fraction^n))
    have a := integral_mono_ae q ((finite true x).add (finite false x))
    simp only [Pi.add_apply,Pi.sub_apply] at a
    erw [integral_const_mul,integral_sub ((u.add v).add w) ((v.add (w.const_mul _)).const_mul _),
      integral_add (u.add v) w,integral_add u v,integral_const_mul,integral_add v (w.const_mul _),
      integral_const_mul,integral_add (finite true x) (finite false x)] at a
    simp only [A.total,B.total] at a
    rw [pow_succ]
    apply le_trans (mul_le_mul_of_nonneg_left (mass_floor T x hx) (pow_nonneg fraction_pos n))
    apply a
    filter_upwards [good] with i hi
    simp only [Pi.add_apply,term,plus,minus,map_add,map_sub]
    exact minority_local (child i hi) (ih i hi) _ _ _

theorem two_classical {e : ℝ} (h : e ∈ risks (1/2) 2) : 0.04289 ≤ e := by
  obtain ⟨f,g,x,hx,rfl⟩ := h
  have k := g.classical x hx
  unfold fraction at k
  have b : √(1/2) ≤ 0.70711 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  nlinarith only [k,b,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2)]

end Quantum.Spin.Phase.Measured

end
