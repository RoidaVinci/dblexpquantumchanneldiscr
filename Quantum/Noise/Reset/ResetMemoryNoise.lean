import Quantum.Noise.Reset.ResetMemoryCircuit

noncomputable section
open Real Set Finset
namespace Quantum.Memory.Experiment.Reset.Physical

variable {E F H L I J : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [Fintype L] [Fintype I] [Fintype J] {a b d η : ℝ} {n : ℕ}

lemma average_const (η : ℝ) (n : ℕ) (z : ℝ) : average η n (fun _ => z) = z := by
  induction n with
  | zero => rfl
  | succ n ih => rw [average,ih]; ring

lemma average_add (η : ℝ) (n : ℕ) (f g : Risk) :
    average η n (fun l => f l + g l) = average η n f + average η n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [average,ih]; ring

lemma average_mul (η : ℝ) (n : ℕ) (c : ℝ) (f : Risk) :
    average η n (fun l => c * f l) = c * average η n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [average,ih]; ring

lemma average_sum (η : ℝ) (n : ℕ) (f : L → Risk) :
    average η n (fun l => ∑ i, f i l) = ∑ i, average η n (f i) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [average,ih,mul_sum,sum_add_distrib]

def avg (η : ℝ) (n : ℕ) (f : Profile F) (x : F) := average η n (fun l => f l x)

omit [NormedAddCommGroup F] [InnerProductSpace ℂ F] in
lemma avg_const (η : ℝ) (n : ℕ) (f : F → ℝ) : avg η n (fun _ => f) = f :=
  funext fun _ => average_const _ _ _

omit [NormedAddCommGroup F] [InnerProductSpace ℂ F] in
lemma average_risk (η : ℝ) (n : ℕ) (f g : Profile F) (x : F) :
    average η n (fun l => (f l x + g l x)/2) = (avg η n f x + avg η n g x)/2 := by
  simp only [div_eq_inv_mul,average_mul,average_add,avg]

end Quantum.Memory.Experiment.Reset.Physical
