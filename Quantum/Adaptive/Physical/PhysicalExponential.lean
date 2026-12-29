import Quantum.Adaptive.Physical.PhysicalRate
import Quantum.Memory.Examples.MemoryExamples
import Quantum.Adaptive.Rates.Classification

noncomputable section
open Finset Set Real Quantum.Height Quantum.Sharing Quantum.Capacity Quantum.Individual.Examples
open Quantum.Individual (Channel)
open Quantum.General (readout readout_total pay after_pay outcome outcome_nn outcome_sum affinity
  affinity_lt weighted_sum choose_lower distinguishing_probe channelAction)
open scoped ComplexConjugate InnerProductSpace
namespace Quantum.Physical

variable {E F I J H K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  {A : Channel I E F} {B : Channel J E F} {m n : ℕ}

def reset {x : H} (hx : ‖x‖ = 1) : Channel Unit ℂ H where
  A _ := { toFun z := z • x
           map_add' := by intros; simp [add_smul]
           map_smul' := by intros; simp [mul_smul] }
  total z := by simp [norm_smul,hx]

omit [FiniteDimensional ℂ H] in
lemma reset_shareable (Y : OrthonormalBasis L ℂ H) {x : H} (hx : ‖x‖ = 1) (m : ℕ) :
    Shareable m (matrix (reset hx) (OrthonormalBasis.singleton Unit ℂ) Y) := by
  let u := fun _ _ : Unit => (1:ℂ)
  let v := fun _ : Unit => coords Y x
  have q : ∀ k, ∑ b, v k b * conj (v k b) = 1 := by
    intro k
    simpa [v,coords,mul_comm,inner_self_eq_norm_sq_to_K,hx] using coef_gram Y x x
  have eq : entries (reset hx) (OrthonormalBasis.singleton Unit ℂ) Y =
      (fun i b k => u i k * v k b) := by
    funext i b k
    simp [entries,reset,u,v]
  rw [matrix,eq]
  apply prepare_shareable u v q _ m
  refine ⟨⟨Unit,inferInstance,_,rfl⟩,?_⟩
  intro i j
  simpa [u,kraus] using q ()

lemma Tree.reset_input {f g : H → ℝ} (tree : Tree A B m H n false f g)
    {x : H} (hx : ‖x‖ = 1) :
    Tree A B m ℂ n true (fun z => f x*‖z‖^2) (fun z => g x*‖z‖^2) := by
  have t := Tree.memory (reset hx) _ _ (reset_shareable (stdOrthonormalBasis ℂ H) hx m) tree
  have eq {p : H → ℝ} (h : Good p) : (reset hx).apply p = (fun z => p x*‖z‖^2) := by
    funext z
    rw [Individual.Channel.apply,Fintype.sum_unique]
    exact (h.scale z x).trans (mul_comm _ _)
  rwa [eq tree.embed.2.1,eq tree.embed.2.2] at t

theorem repeated (A : Channel I E F) (B : Channel J E F) (m : ℕ)
    (R : OrthonormalBasis L ℂ (Ref K F)) {x : Ref K E} (hx : ‖x‖ = 1) (n : ℕ) :
    ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → ∃ f g : Ref K E → ℝ,
      Tree A B m (Ref K E) n false f g ∧
      a*f x + b*g x ≤ √a*√b*affinity (outcome A R x) (outcome B R x) ^ n := by
  induction n with
  | zero =>
    intro a b ha hb
    rcases le_total a b with h|h
    · refine ⟨_,_,.stop Qubit.injectSecond false,?_⟩
      simpa [Qubit.injectSecond,both,hx] using choose_lower ha h
    · refine ⟨_,_,.stop injectFirst false,?_⟩
      simpa [injectFirst,both,hx,mul_comm] using choose_lower hb h
  | succ n ih =>
    intro a b ha hb
    choose f g h using fun i => ih (a*outcome A R x i) (b*outcome B R x i)
      (mul_nonneg ha (outcome_nn A R x i)) (mul_nonneg hb (outcome_nn B R x i))
    let c := fun i => f i x
    let d := fun i => g i x
    have tr : Tree A B m (Ref K F) n true (pay R c) (pay R d) :=
      Tree.record ⟨readout R,readout_total R⟩ (fun i z => c i*‖z‖^2) (fun i z => d i*‖z‖^2)
        (fun i => (h i).1.reset_input hx)
    refine ⟨_,_,.device tr,?_⟩
    rw [after_pay,after_pay]
    exact weighted_sum a b ha hb _ _ c d n (fun i => (h i).2)

theorem exponential_upper (d : channelAction A ≠ channelAction B) :
    ∃ q ∈ Ioo (0:ℝ) 1, ∀ m n : ℕ, ∃ r ∈ risks A B m n, r ≤ q^n/2 := by
  obtain ⟨L,_,R,x,hx,e⟩ := distinguishing_probe d
  let u := affinity (outcome A R x) (outcome B R x)
  have nn : 0 ≤ u := sum_nonneg fun _ _ => mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)
  have lt : u < 1 := affinity_lt (outcome_nn A R x) (outcome_nn B R x)
    (outcome_sum A R hx) (outcome_sum B R hx) e
  refine ⟨(1+u)/2,⟨by linarith,by linarith⟩,fun m n => ?_⟩
  obtain ⟨f,g,tree,h⟩ := repeated A B m R hx n 1 1 zero_le_one zero_le_one
  refine ⟨_,⟨_,inferInstance,inferInstance,inferInstance,f,g,x,tree,hx,rfl⟩,?_⟩
  simp only [sqrt_one,one_mul] at h
  exact div_le_div_of_nonneg_right (h.trans (pow_le_pow_left₀ nn (by linarith) n)) (by norm_num)

end Quantum.Physical
