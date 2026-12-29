import Quantum.Noise.Replacement.HiddenRate
import Quantum.Noise.Reset.ResetMemoryNoise

noncomputable section
open Set Real Finset Quantum.Individual Quantum.Height Quantum.Sharing Quantum.General Quantum.Control
open Quantum.Memory.Experiment.Reset
open Quantum.Memory.Experiment.Reset.Physical (avg average_sum avg_const average_risk)
namespace Quantum.Hidden
variable {E F I J D H L K : Type} [Fintype I] [Fintype J] [Fintype D] [Fintype L] [Fintype K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  {A : Channel I E F} {B : Channel J E F} {W : Channel D E F} {n : ℕ}
  {f g : List Bool → H → ℝ}

theorem Circuit.mean_good (T : Circuit A B W H n f g) (η : ℝ) (h : η ∈ Icc (0:ℝ) 1) :
    Qubit.Effect (avg η n f) ∧ Qubit.Effect (avg η n g) := by
  have mean (u : List Bool → H → ℝ) (p : ∀ l : List Bool, l.length = n → Qubit.Effect (u l)) :
      Qubit.Effect (avg η n u) := by
    clear T
    induction n generalizing u with
    | zero => exact p [] rfl
    | succ n ih =>
      have l := ih (fun v => u (false::v)) (fun v hv => p _ (by simp [hv]))
      have r := ih (fun v => u (true::v)) (fun v hv => p _ (by simp [hv]))
      let a := avg η n (fun v => u (false::v))
      let b := avg η n (fun v => u (true::v))
      have lo := sub_nonneg.mpr h.2
      change Qubit.Effect (fun x => (1-η)*a x+η*b x)
      refine ⟨fun x => add_nonneg (mul_nonneg lo (l.nn x)) (mul_nonneg h.1 (r.nn x)),
        fun x => ?_,fun c x => ?_,fun x hx c y => ?_⟩
      · have u₁ : a x ≤ ‖x‖^2 := l.le x
        have u₂ : b x ≤ ‖x‖^2 := r.le x
        linarith [mul_le_mul_of_nonneg_left u₁ lo,mul_le_mul_of_nonneg_left u₂ h.1]
      · have s : a (c • x) = ‖c‖^2 * a x := l.scale c x
        have t : b (c • x) = ‖c‖^2 * b x := r.scale c x
        rw [s,t];ring
      · have s : (1-η)*a x = 0 := by
          have z : 0 ≤ η*b x := mul_nonneg h.1 (r.nn x)
          exact le_antisymm (by linarith) (mul_nonneg lo (l.nn x))
        have t : η*b x = 0 := by linarith
        have u₁ : (1-η)*a (c • x+y) = (1-η)*a y := by
          rcases mul_eq_zero.mp s with z|z
          · rw [z,zero_mul,zero_mul]
          · exact congrArg ((1-η)*·) (l.kill _ z _ _)
        have u₂ : η*b (c • x+y) = η*b y := by
          rcases mul_eq_zero.mp t with z|z
          · rw [z,zero_mul,zero_mul]
          · exact congrArg (η*·) (r.kill _ z _ _)
        exact congrArg₂ (·+·) u₁ u₂
  exact ⟨mean f (fun l e => (T.simulate l e).good.1.toEffect),
    mean g (fun l e => (T.simulate l e).good.2.toEffect)⟩

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
lemma avg_record (η : ℝ) (n : ℕ) (T : Channel L E F) (a : L → List Bool → F → ℝ) :
    avg η n (fun l => branch T (fun i => a i l)) = branch T (fun i => avg η n (a i)) := by
  funext x
  exact average_sum η n (fun i l => a i l (T.A i x))

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
lemma avg_event (η : ℝ) (n : ℕ) (A : Channel I E F) (W : Channel D E F)
    (p : List Bool → Ref K F → ℝ) (x : Ref K E) :
    avg η (n+1) (event A W p) x = (1-η)*after A (avg η n p) x + η*after W (avg η n p) x := by
  change (1-η)*average η n (fun l => after A (p l) x) +
    η*average η n (fun l => after W (p l) x) = _
  simp only [avg,after,average_sum]

def lawAt (η : ℝ) (A : Channel I E F) (W : Channel D E F) (R : OrthonormalBasis L ℂ (Ref K F))
    (x : Ref K E) (i : L) := (1-η)*outcome A R x i+η*outcome W R x i

def repeatMap (R : OrthonormalBasis L ℂ (Ref K F)) (x : Ref K E) (hx : ‖x‖ = 1) :
    Channel L (Ref K F) (Ref K E) where
  A i := (readout R i).smulRight x
  total y := by simpa [norm_smul,hx] using readout_total R y

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
lemma mean_call (η : ℝ) (n : ℕ) (A : Channel I E F) (W : Channel D E F)
    (R : OrthonormalBasis L ℂ (Ref K F)) (x : Ref K E) (hx : ‖x‖ = 1)
    (a : L → List Bool → Ref K E → ℝ) (h : ∀ i, Qubit.Effect (avg η n (a i))) :
    avg η (n+1) (event A W (fun l => branch (repeatMap R x hx) (fun i => a i l))) x =
      ∑ i, avg η n (a i) x * lawAt η A W R x i := by
  rw [avg_event,avg_record]
  have e : branch (repeatMap R x hx) (fun i => avg η n (a i)) = pay R (fun i => avg η n (a i) x) := by
    funext y
    apply sum_congr rfl
    intro i _
    exact ((h i).scale _ x).trans (mul_comm _ _)
  rw [e,after_pay,after_pay,mul_sum,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by unfold lawAt;ring

end Quantum.Hidden
