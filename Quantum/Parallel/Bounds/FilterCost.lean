import Quantum.Parallel.Bounds.FilterBranches

noncomputable section
open Finset Quantum.Height Quantum.Sharing
namespace Quantum.FilterPower
variable {I J K L R : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L] [Fintype R]

def energy2 (c : R → I → ℂ) := ∑ r, ∑ i, ‖c r i‖^2

lemma energy2_nn (c : R → I → ℂ) : 0 ≤ energy2 c :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

lemma energy2_tensor (c : R → I → ℂ) (n : ℕ) : energy2 (tensor c n) = energy2 c ^ n := by
  induction n with
  | zero => change (∑ _ : Unit, ∑ _ : Unit, ‖(1:ℂ)‖^2) = _;simp
  | succ n ih =>
    rw [pow_succ',← ih]
    change energy2 (kron c (tensor c n)) = _
    simp only [energy2,kron,Fintype.sum_prod_type,norm_mul,mul_pow,← mul_sum,← sum_mul]

lemma combination_bound {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (c : R → I → ℂ) (y : I → E) :
    ∑ r, ‖∑ i, c r i • y i‖^2 ≤ energy2 c * ∑ i, ‖y i‖^2 := by
  rw [energy2,sum_mul]
  apply sum_le_sum
  intro r _
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_smul]
  exact sum_mul_sq_le_sq_mul_sq _ (fun i => ‖c r i‖) (fun i => ‖y i‖)

def scaleRows (g : R → ℕ) (f : R → Op J L) (t : ℝ) (r : R) :=
  (↑(Real.sqrt (t^g r)):ℂ) • f r

omit [Fintype R] in
lemma scale_eq (g : R → ℕ) (f : R → Op J L) (t : ℝ) :
    uncurryOp (scaleRows g f t) = mat g f t := rfl

def spans (a : I → Op J L) := Submodule.span ℂ (Set.range a)

theorem lift_bound (a : I → Op J L) (f : R → Op J L) (g : R → ℕ)
    (h : ∀ r, f r ∈ spans a) : ∃ D : ℝ, 0 < D ∧ ∀ t ∈ Set.Icc (0:ℝ) 1,
      ∃ c : R → I → ℂ, combination c a = scaleRows g f t ∧ energy2 c ≤ D^2 := by
  choose z hz using fun r => (Submodule.mem_span_range_iff_exists_fun ℂ).mp (h r)
  have zn := energy2_nn z
  refine ⟨energy2 z+1,by positivity,fun t ht => ?_⟩
  refine ⟨fun r i => (↑(Real.sqrt (t^g r)):ℂ) * z r i,?_,?_⟩
  · funext r
    simp only [combination,scaleRows,mul_smul,← smul_sum,hz]
  · refine le_trans (b := energy2 z) ?_ (by nlinarith)
    apply sum_le_sum
    intro r _
    apply sum_le_sum
    intro i _
    rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (pow_nonneg ht.1 _)]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ ht.1 ht.2)

variable [DecidableEq K]

def loss (a : I → Op J L) (n : ℕ) (x : K × Word J n → ℂ)
    (P : State (K × Word L n) →ₗ[ℂ] State (K × Word L n)) :=
  ∑ i, ‖P (branches a n x i)‖^2

lemma loss_nn (a : I → Op J L) (n : ℕ) (x : K × Word J n → ℂ)
    (P : State (K × Word L n) →ₗ[ℂ] State (K × Word L n)) : 0 ≤ loss a n x P :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem loss_bound (a : I → Op J L) (c : R → I → ℂ) {D : ℝ} (h : energy2 c ≤ D^2)
    (n : ℕ) (x : K × Word J n → ℂ) (P : State (K × Word L n) →ₗ[ℂ] State (K × Word L n)) :
    loss (combination c a) n x P ≤ (D^n)^2 * loss a n x P := by
  unfold loss
  simp only [branches_combination,map_sum,map_smul]
  refine (combination_bound (tensor c n) (fun i => P (branches a n x i))).trans ?_
  rw [energy2_tensor,← pow_mul,mul_comm n 2,pow_mul]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (energy2_nn _) h n) (loss_nn a n x P)

end Quantum.FilterPower
