import Quantum.Noise.Replacement.HiddenRepeat

noncomputable section
open Set Real Finset Quantum.Individual Quantum.Height Quantum.General
open Quantum.Memory.Experiment.Reset
open Quantum.Memory.Experiment.Reset.Physical (avg average_risk)
namespace Quantum.Hidden
variable {E F I J D L K : Type} [Fintype I] [Fintype J] [Fintype D] [Fintype L] [Fintype K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {A : Channel I E F} {B : Channel J E F} {W : Channel D E F} {η : ℝ}

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
lemma law_nn (he : η ∈ Icc (0:ℝ) 1) (A : Channel I E F) (W : Channel D E F)
    (R : OrthonormalBasis L ℂ (Ref K F)) (x : Ref K E) (i : L) : 0 ≤ lawAt η A W R x i :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr he.2) (outcome_nn _ _ _ _))
    (mul_nonneg he.1 (outcome_nn _ _ _ _))

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
lemma law_sum (η : ℝ) (A : Channel I E F) (W : Channel D E F)
    (R : OrthonormalBasis L ℂ (Ref K F)) {x : Ref K E} (hx : ‖x‖ = 1) :
    ∑ i, lawAt η A W R x i = 1 := by
  unfold lawAt
  rw [sum_add_distrib,← mul_sum,← mul_sum,outcome_sum A R hx,outcome_sum W R hx];ring

theorem repeat_test (A : Channel I E F) (B : Channel J E F) (W : Channel D E F)
    (he : η ∈ Icc (0:ℝ) 1) (R : OrthonormalBasis L ℂ (Ref K F)) {x : Ref K E}
    (hx : ‖x‖ = 1) (n : ℕ) : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
    ∃ f g : List Bool → Ref K E → ℝ, Circuit A B W (Ref K E) n f g ∧
      a * avg η n f x + b * avg η n g x ≤
        √a*√b*affinity (lawAt η A W R x) (lawAt η B W R x) ^ n := by
  induction n with
  | zero =>
    intro a b ha hb
    rcases le_total a b with h|h
    · refine ⟨_,_,Circuit.stop Qubit.injectSecond 0,?_⟩
      simpa [avg,average,miss₀,miss₁,Qubit.injectSecond,both,hx] using choose_lower ha h
    · refine ⟨_,_,Circuit.stop injectFirst 0,?_⟩
      simpa [avg,average,miss₀,miss₁,injectFirst,both,hx,mul_comm] using choose_lower hb h
  | succ n ih =>
    intro a b ha hb
    choose f g t u using fun i => ih (a*lawAt η A W R x i) (b*lawAt η B W R x i)
      (mul_nonneg ha (law_nn he A W R x i)) (mul_nonneg hb (law_nn he B W R x i))
    refine ⟨_,_,Circuit.use (Circuit.record (repeatMap R x hx) t),?_⟩
    rw [mean_call η n A W R x hx f (fun i => ((t i).mean_good η he).1),
      mean_call η n B W R x hx g (fun i => ((t i).mean_good η he).2)]
    exact weighted_sum a b ha hb _ _ (fun i => avg η n (f i) x) (fun i => avg η n (g i) x) n u

lemma trim (η : ℝ) (n : ℕ) (f : Risk) :
    average η n (fun l => if l.length = n then f l else 0) = average η n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [average,List.length_cons,Nat.succ.injEq]
    rw [ih (fun l => f (false::l)),ih (fun l => f (true::l))]

theorem repeated_upper (A : Channel I E F) (B : Channel J E F) (W : Channel D E F)
    (he : η ∈ Icc (0:ℝ) 1) (R : OrthonormalBasis L ℂ (Ref K F)) {x : Ref K E}
    (hx : ‖x‖ = 1) (n : ℕ) :
    noisy A B W n η ≤ affinity (lawAt η A W R x) (lawAt η B W R x) ^ n / 2 := by
  obtain ⟨f,g,T,u⟩ := repeat_test A B W he R hx n 1 1 zero_le_one zero_le_one
  let p : Risk := fun l => (f l x + g l x)/2
  have w : (fun l : List Bool => if l.length = n then p l else 0) ∈ strategies A B W n :=
    ⟨_,inferInstance,inferInstance,inferInstance,f,g,x,T,hx,fun _ => rfl⟩
  have b : BddBelow (average η n '' strategies A B W n) := by
    refine ⟨0,?_⟩
    rintro r ⟨q,hq,rfl⟩
    exact (between he n (b:=1) (f:=q) (fun l _ => (model A B W n).prob q hq l)).1
  apply (csInf_le b (Set.mem_image_of_mem _ w)).trans
  rw [trim]
  unfold p
  rw [average_risk]
  simp only [sqrt_one,one_mul] at u
  exact div_le_div_of_nonneg_right u (by norm_num)

theorem fixed (d : channelAction A ≠ channelAction B) (W : Channel D E F)
    (he : η ∈ Ioo (0:ℝ) 1) : ∃ q ∈ Ioo (0:ℝ) 1, ∀ n : ℕ,
    η^n/2 ≤ noisy A B W n η ∧ noisy A B W n η ≤ q^n/2 := by
  obtain ⟨L,_,R,x,hx,e⟩ := distinguishing_probe d
  have hc := Ioo_subset_Icc_self he
  let p := lawAt η A W R x
  let q := lawAt η B W R x
  have ne : p ≠ q := by
    intro h
    apply e
    funext i
    exact mul_left_cancel₀ (sub_pos.mpr he.2).ne' (add_right_cancel (congrFun h i))
  have z : 0 ≤ affinity p q := sum_nonneg fun _ _ => mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)
  have b := affinity_lt (law_nn hc A W R x) (law_nn hc B W R x)
    (law_sum η A W R hx) (law_sum η B W R hx) ne
  refine ⟨(1+affinity p q)/2,⟨by linarith,by linarith⟩,fun n =>
    ⟨(le_max_right _ _).trans (reset A B W hc n).1,?_⟩⟩
  exact (repeated_upper A B W hc R hx n).trans
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ z (by linarith) n) (by norm_num))

end Quantum.Hidden
