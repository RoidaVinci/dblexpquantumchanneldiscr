import Quantum.Parallel.Bounds.FilterBound
import Quantum.Adaptive.Height.Weighted

noncomputable section
open Set Finset Quantum.Sharing Quantum.Height
namespace Quantum.FilterPower
variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

abbrev Op (J L : Type) [Fintype J] [Fintype L] := State J →ₗ[ℂ] State L
def rowEntry (a : Op J L) (l : L) (j : J) := a (EuclideanSpace.basisFun J ℂ j) l

lemma row_apply (a : Op J L) (x : J → ℂ) (l : L) :
    (a (state x)) l = ∑ j, rowEntry a l j * x j := by
  let P := (PiLp.proj 2 (fun _ : L => ℂ) l).toLinearMap.comp a
  change P (state x) = _
  rw [← (EuclideanSpace.basisFun J ℂ).sum_repr (state x),map_sum]
  apply sum_congr rfl
  intro j _
  rw [EuclideanSpace.basisFun_repr,map_smul,mul_comm]
  rfl

def mat (g : I → ℕ) (a : I → Op J L) (t : ℝ) (i : I × L) (j : J) :=
  (↑(Real.sqrt (t^g i.1)):ℂ) * rowEntry (a i.1) i.2 j

omit [Fintype I] in
lemma mat_sub (g : I → ℕ) (a b : I → Op J L) (t : ℝ) :
    mat g (a-b) t = mat g a t - mat g b t := by
  funext i j
  simp [mat,rowEntry,mul_sub]

lemma mat_sq (g : I → ℕ) (a : I → Op J L) {t : ℝ} (p : 0 ≤ t) (x : J → ℂ) :
    len (applyM (mat g a t) x)^2 = weight g a t (state x) := by
  rw [len_sq,Fintype.sum_prod_type,weight]
  apply sum_congr rfl
  intro i _
  rw [PiLp.norm_sq_eq_of_L2,mul_sum]
  apply sum_congr rfl
  intro l _
  rw [row_apply]
  simp only [applyM,mat,mul_assoc,← mul_sum,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,
    sq_abs,Real.sq_sqrt (pow_nonneg p _)]

def radius (C : ℝ) (n : ℕ) := 1/(4*(C+1)*n)^2

lemma radius_mem {C : ℝ} (h : 0 < C) {n : ℕ} (hn : 0 < n) : radius C n ∈ Ioc (0:ℝ) 1 := by
  have u : (1:ℝ) ≤ n := by exact_mod_cast hn
  unfold radius
  exact ⟨by positivity,(div_le_one (by positivity)).mpr (one_le_pow₀ (one_le_mul_of_one_le_of_one_le
    (by linarith) u))⟩

lemma radius_rel {C : ℝ} (h : 0 < C) {n : ℕ} (hn : 0 < n) :
    C * radius C n ≤ (1/(4*(n:ℝ)))^2 := by
  have p : (0:ℝ) < n := by exact_mod_cast hn
  unfold radius
  field_simp
  nlinarith

lemma radius_lower {C D : ℝ} (h : 0 < C) (q : 0 < D) {n : ℕ} (hn : 0 < n) (d : ℕ) :
    D ≤ ((D+1)*(4*(C+1))^d * (n:ℝ)^d)^2 * (radius C n)^d := by
  have p : (0:ℝ) < n := by exact_mod_cast hn
  rw [mul_assoc,← mul_pow,mul_pow (D+1),mul_assoc,← pow_mul, mul_comm d 2,pow_mul,← mul_pow]
  have e : (4*(C+1)*n)^2 * radius C n = 1 := by unfold radius; field_simp
  rw [e,one_pow,mul_one]
  nlinarith

theorem from_height {A B : Space (State J) (State L)} {d : ℕ} (h : level A B (d+1) = ⊥) :
    ∃ C M : ℝ, 0 < C ∧ 0 < M ∧ ∀ n : ℕ, 0 < n →
      let g : Row A B (d+1) → ℕ := grade
      let U := mat g left (radius C n)
      let V := mat g right (radius C n)
      Rel (V-U) U (1/(4*n)) ∧ Lower U (M*n^d) := by
  let I := Row A B (d+1)
  let a : I → Op J L := left
  let b : I → Op J L := right
  let g : I → ℕ := grade
  obtain ⟨C,p,e⟩ := weight_diff g a b triangular
  obtain ⟨D,q,f⟩ := weight_lower g a d (fun i => Nat.le_of_lt_succ i.1.isLt) (separate h)
  let M := (D+1)*(4*(C+1))^d
  have m : 0 < M := by unfold M; positivity
  refine ⟨C,M,p,m,fun n hn => ?_⟩
  have t := radius_mem p hn
  have u : radius C n ∈ Icc (0:ℝ) 1 := ⟨t.1.le,t.2⟩
  change Rel (mat g b (radius C n) - mat g a (radius C n)) (mat g a (radius C n)) _ ∧
    Lower (mat g a (radius C n)) _
  constructor
  · intro x
    have rev (v w : I × L → ℂ) : len (v-w) = len (w-v) := norm_sub_rev (state v) (state w)
    rw [map_sub,rev,← map_sub,← mat_sub]
    apply (sq_le_sq₀ (len_nn _) (mul_nonneg (by positivity) (len_nn _))).mp
    rw [mul_pow,mat_sq _ _ u.1,mat_sq _ _ u.1]
    exact (e _ u _).trans (mul_le_mul_of_nonneg_right (radius_rel p hn) (weight_nn _ _ u.1 _))
  · intro x
    apply (sq_le_sq₀ (len_nn _) (mul_nonneg (by positivity) (len_nn _))).mp
    rw [mul_pow,mat_sq _ _ u.1]
    apply le_of_mul_le_mul_left _ (pow_pos t.1 d)
    refine (f _ u (state x)).trans ?_
    rw [← mul_assoc,mul_comm ((radius C n)^d)]
    exact mul_le_mul_of_nonneg_right (radius_lower p q hn d) (weight_nn _ _ u.1 _)

end Quantum.FilterPower
