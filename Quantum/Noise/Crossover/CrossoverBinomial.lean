import Quantum.Experiments.TwoCalls.ExperimentReset

noncomputable section
open Set Finset Quantum.Memory.Experiment.Reset
namespace Quantum.Crossover

def surviving : List Bool → ℕ
  | [] => 0
  | true::u => surviving u
  | false::u => surviving u + 1

def weight (u : ℝ) (n j : ℕ) := (n.choose j:ℝ) * (1-u)^j * u^(n-j)
def expectation (u : ℝ) (n : ℕ) (P : ℕ → ℝ) := ∑ j ∈ range (n+1), weight u n j * P j

lemma expectation_step (u : ℝ) (n : ℕ) (P : ℕ → ℝ) :
    expectation u (n+1) P = (1-u) * expectation u n (fun j => P (j+1)) +
      u * expectation u n P := by
  have step (j : ℕ) (hj : j ∈ range (n+1)) : weight u (n+1) (j+1) * P (j+1) =
      (1-u)*(weight u n j * P (j+1)) + u*(weight u n (j+1) * P (j+1)) := by
    have h := mem_range.mp hj
    unfold weight
    rw [Nat.choose_succ_succ',Nat.cast_add,Nat.succ_sub_succ_eq_sub,pow_succ (1-u) j]
    by_cases h' : j = n
    · subst j
      simp [Nat.choose_succ_self]
      ring
    · have q : n-j = n-(j+1)+1 := by omega
      rw [q,pow_succ u]
      ring
  unfold expectation
  rw [sum_range_succ',sum_congr rfl step,sum_add_distrib,add_assoc,mul_sum,mul_sum]
  congr 1
  conv_rhs => rw [sum_range_succ']
  conv_lhs => rw [sum_range_succ]
  simp [weight,pow_succ]
  ring

theorem expectation_le {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (n : ℕ) (P : ℕ → ℝ)
    (f : Risk) (cond : ∀ l : List Bool, l.length = n → P (surviving l) ≤ f l) :
    expectation u n P ≤ average u n f := by
  induction n generalizing f P with
  | zero => simpa [expectation,weight,average,surviving] using cond [] rfl
  | succ n ih =>
    rw [expectation_step,average]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (ih _ _ (fun l hl => cond (false::l) (by simp [hl])))
        (sub_nonneg.mpr hu.2))
      (mul_le_mul_of_nonneg_left (ih _ _ (fun l hl => cond (true::l) (by simp [hl]))) hu.1)

theorem term_le {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) {P : ℕ → ℝ} (hp : ∀ j, 0 ≤ P j)
    {j n : ℕ} (hj : j ≤ n) : weight u n j * P j ≤ expectation u n P := by
  unfold expectation
  apply single_le_sum _ (mem_range.mpr (Nat.lt_succ_of_le hj))
  intro k _
  unfold weight
  have a := hu.1
  have b := sub_nonneg.mpr hu.2
  have z := hp k
  positivity

end Quantum.Crossover
