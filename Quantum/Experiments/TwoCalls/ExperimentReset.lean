import Quantum.Foundations.Gram

noncomputable section
open Real Set
namespace Quantum.Memory.Experiment.Reset

abbrev Risk := List Bool → ℝ

/-- Conditional risk given the reset pattern. Fold the independent coins. -/
def average (p : ℝ) : ℕ → Risk → ℝ
  | 0, f => f []
  | n + 1, f => (1-p) * average p n (fun u => f (false::u)) +
    p * average p n (fun u => f (true::u))

def valid (f : Risk) := ∀ l, f l ∈ Icc (0:ℝ) 1

theorem between {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (n : ℕ) {a b : ℝ} {f : Risk}
    (h : ∀ l : List Bool, l.length = n → f l ∈ Icc a b) : average p n f ∈ Icc a b := by
  induction n generalizing f with
  | zero => exact h [] rfl
  | succ n ih =>
    obtain ⟨l,u⟩ := ih (f:=fun v => f (false::v)) (fun v hv => h _ (by simp [hv]))
    obtain ⟨l',u'⟩ := ih (f:=fun v => f (true::v)) (fun v hv => h _ (by simp [hv]))
    rw [average]
    constructor
    · linarith [mul_le_mul_of_nonneg_left l (sub_nonneg.mpr hp.2),mul_le_mul_of_nonneg_left l' hp.1]
    · linarith [mul_le_mul_of_nonneg_left u (sub_nonneg.mpr hp.2),mul_le_mul_of_nonneg_left u' hp.1]

theorem zero (n : ℕ) (f : Risk) : average 0 n f = f (List.replicate n false) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp [average,ih,List.replicate_succ]

theorem comparison {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (n : ℕ) {f : Risk} (h : valid f) :
    p^n * f (List.replicate n true) ≤ average p n f ∧
    average p n f ≤ average 0 n f + n*p := by
  induction n generalizing f with
  | zero => simp [average]
  | succ n ih =>
    let u := fun l => f (false::l)
    let v := fun l => f (true::l)
    have x := (ih (f:=u) (fun l => h _)).2
    have y := (ih (f:=v) (fun l => h _)).1
    have l := (between hp n (f:=u) (fun l _ => h _)).1
    have r := (between hp n (f:=v) (fun l _ => h _)).2
    rw [average,average,List.replicate_succ,Nat.cast_succ,pow_succ',mul_assoc]
    change p*(p^n * v _) ≤ (1-p)*average p n u + p*average p n v ∧
      (1-p)*average p n u + p*average p n v ≤ (1-0)*average 0 n u + 0*average 0 n v + _
    constructor
    · linarith [mul_le_mul_of_nonneg_left y hp.1, mul_nonneg (sub_nonneg.mpr hp.2) l]
    · linarith [mul_nonneg hp.1 l,mul_le_mul_of_nonneg_left r hp.1]

def optimal (B : Set Risk) (n : ℕ) (p : ℝ) := sInf (average p n '' B)

end Quantum.Memory.Experiment.Reset
