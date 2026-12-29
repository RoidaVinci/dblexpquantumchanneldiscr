import Quantum.Parallel.Bounds.FilterCost
import Quantum.Memory.Sharing.SharingForms

noncomputable section
open Finset Quantum.Height Quantum.Sharing Quantum.Qubit
namespace Quantum.FilterPower
variable {I J K L R S : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
  [Fintype R] [Fintype S] [DecidableEq K]

abbrev Readout (K L : Type) [Fintype K] [Fintype L] (n : ℕ) :=
  State (K × Word L n) →ₗᵢ[ℂ] Double (State (K × Word L n))

def risk (a : I → Op J L) (b : S → Op J L) (n : ℕ) (x : K × Word J n → ℂ)
    (T : Readout K L n) := (loss a n x (rightMap T)+loss b n x (leftMap T))/2

omit [DecidableEq K] in
lemma split_test (n : ℕ) (x y : K × Word (I × L) n → ℂ) (T : Readout K L n)
    (h : len (y-x) ≤ len x/2) : len x^2 ≤ 4*((∑ i, ‖rightMap T (split n x i)‖^2) +
      (∑ i, ‖leftMap T (split n y i)‖^2)) := by
  have u := sum_le_sum (s := univ) fun i _ => (Test.stop T).uniform (split n x i) (split n y i)
  simp only [penalty,← mul_sum,sum_add_distrib,← split_sub,split_mass] at u
  have d : len (x-y) = len (y-x) := norm_sub_rev (state x) (state y)
  rw [d] at u
  simp only [rightMap,leftMap,LinearMap.coe_mk,AddHom.coe_mk]
  linarith only [u,pow_le_pow_left₀ (len_nn _) h 2]

theorem compressed_error (a b : R → Op J L) {c M : ℝ}
    (approx : Rel (uncurryOp b-uncurryOp a) (uncurryOp a) c) (inj : Lower (uncurryOp a) M)
    (p : 0 ≤ c) (q : 0 < M) {n : ℕ} (m : n*c ≤ 1/4) (x : K × Word J n → ℂ) (hx : len x = 1)
    (T : Readout K L n) : 1 ≤ 8*(M^n)^2 * risk a b n x T := by
  have l := joint_lower inj q.le n x
  rw [hx] at l
  have z := pow_le_pow_left₀ zero_le_one l 2
  rw [one_pow,mul_pow] at z
  have u := split_test _ _ _ T (joint_close approx p m x)
  unfold risk loss branches
  linarith only [z,mul_le_mul_of_nonneg_left u (sq_nonneg (M^n))]

lemma two_filters (a : I → Op J L) (b : S → Op J L) (f : R → I → ℂ) (g : R → S → ℂ)
    {D : ℝ} (h : energy2 f ≤ D^2) (k : energy2 g ≤ D^2) (n : ℕ) (x : K × Word J n → ℂ)
    (T : Readout K L n) : risk (combination f a) (combination g b) n x T ≤ (D^n)^2 * risk a b n x T := by
  unfold risk
  linarith only [loss_bound a f h n x (rightMap T),loss_bound b g k n x (leftMap T)]

omit [Fintype K] [DecidableEq K] in
theorem all_parallel (a : I → Op J L) (b : S → Op J L) {d : ℕ}
    (h : level (spans a) (spans b) (d+1) = ⊥) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 0 < n → ∀ (K : Type) [Fintype K] [DecidableEq K]
    (x : K × Word J n → ℂ), len x = 1 → ∀ T : Readout K L n,
      1/(8*((C*n^d)^n)^2) ≤ risk a b n x T ∧
      -Real.log (risk a b n x T) ≤ 2*d*n*Real.log n + 2*n*Real.log C + Real.log 8 := by
  let R := Row (spans a) (spans b) (d+1)
  let g : R → ℕ := grade
  obtain ⟨C,M,p,q,u⟩ := from_height h
  obtain ⟨D,z,v⟩ := lift_bound a left g (fun i => (lifted i).property.1)
  obtain ⟨E,w,y⟩ := lift_bound b right g (fun i => (lifted i).property.2.1)
  let H := D+E
  have hp : 0 < H := by unfold H; positivity
  refine ⟨H*M,by positivity,?_⟩
  intro n hn K _ _ x hx T
  have nn : (0:ℝ) < n := by exact_mod_cast hn
  have r := radius_mem p hn
  obtain ⟨f,ef,hf⟩ := v (radius C n) ⟨r.1.le,r.2⟩
  obtain ⟨l,el,hl⟩ := y (radius C n) ⟨r.1.le,r.2⟩
  have a1 := two_filters a b f l (D := H)
    (hf.trans (pow_le_pow_left₀ z.le (le_add_of_nonneg_right w.le) 2))
    (hl.trans (pow_le_pow_left₀ w.le (le_add_of_nonneg_left z.le) 2)) n x T
  rw [ef,el] at a1
  have a2 := compressed_error (scaleRows g left (radius C n)) (scaleRows g right (radius C n))
    (u n hn).1 (u n hn).2 (by positivity) (by positivity) (n := n)
    (by field_simp; exact le_rfl) x hx T
  have main : 1/(8*((H*M*(n:ℝ)^d)^n)^2) ≤ risk a b n x T := by
    rw [div_le_iff₀ (by positivity),mul_assoc H,mul_pow H,mul_pow (H^n)]
    linarith only [a2,mul_le_mul_of_nonneg_left a1 (sq_nonneg ((M*(n:ℝ)^d)^n))]
  exact ⟨main,parallel_log (by positivity) hn d main⟩

end Quantum.FilterPower
