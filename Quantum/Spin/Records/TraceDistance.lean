import Quantum.Spin.Records.Observers
import Quantum.Adaptive.Geometry.Compress

/-! # Binary tests, trace distance and a retained key -/

/-! ## Spectral -/

noncomputable section
open Real Set Finset InnerProductSpace Quantum.Height Quantum.Sharing
open scoped InnerProductSpace ComplexConjugate
namespace Quantum.Spin.Spectral
variable {I J H K : Type} [Fintype I] [Fintype J]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

lemma expand (B : OrthonormalBasis J ℂ H) (M : H →ₗ[ℂ] K) (x : I → H) :
    (∑ j, ⟪M (B j),M (density x (B j))⟫_ℂ) = ↑(∑ i, ‖M (x i)‖^2) := by
  simp only [density,_root_.sum_apply,rankOne_apply,map_sum,map_smul,inner_sum,inner_smul_right]
  rw [sum_comm,Complex.ofReal_sum]
  apply sum_congr rfl
  intro i _
  have h := congrArg (fun z => ⟪M z,M (x i)⟫_ℂ) (B.sum_repr' (x i))
  simp only [map_sum,map_smul,sum_inner,inner_smul_left,inner_conj_symm,inner_self_eq_norm_sq_to_K] at h
  simpa using h

def delta (x : I → H) (y : J → H) : H →ₗ[ℂ] H := (density x).toLinearMap - (density y).toLinearMap

lemma symmetric (x : I → H) (y : J → H) : (delta x y).IsSymmetric := by
  have a (z : I → H) : (density z).IsPositive :=
    ContinuousLinearMap.isPositive_sum _ (fun _ _ => isPositive_rankOne_self _)
  have b : (density y).IsPositive :=
    ContinuousLinearMap.isPositive_sum _ (fun _ _ => isPositive_rankOne_self _)
  exact (a x).isSymmetric.sub b.isSymmetric

variable [FiniteDimensional ℂ H]
abbrev Idx (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] := Fin (Module.finrank ℂ H)
def modes (x : I → H) (y : J → H) : OrthonormalBasis (Idx H) ℂ H := (symmetric x y).eigenvectorBasis rfl
def eigen (x : I → H) (y : J → H) : Idx H → ℝ := (symmetric x y).eigenvalues rfl
def distance (x : I → H) (y : J → H) := (∑ i, |eigen x y i|)/2

lemma weighted (M : H →ₗ[ℂ] K) (x : I → H) (y : J → H) :
    (∑ i, ‖M (x i)‖^2) - (∑ j, ‖M (y j)‖^2) =
    ∑ i, eigen x y i * ‖M (modes x y i)‖^2 := by
  let B := modes x y
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sub,← expand B M x,← expand B M y,← sum_sub_distrib,Complex.ofReal_sum]
  apply sum_congr rfl;intro i _
  have e : density x (B i) - density y (B i) = (eigen x y i:ℂ) • B i :=
    (symmetric x y).apply_eigenvectorBasis rfl i
  rw [← inner_sub_right,← map_sub,e,map_smul,inner_smul_right,inner_self_eq_norm_sq_to_K]
  simp [B]

def gain (M : H →ₗᵢ[ℂ] Double K) (x : I → H) (y : J → H) :=
  ((∑ i, vote M (x i))-(∑ j, vote M (y j)))/2

lemma formula (M : H →ₗᵢ[ℂ] Double K) (x : I → H) (y : J → H) :
    gain M x y = (∑ i, eigen x y i * vote M (modes x y i))/2 := by
  have v (z : H) : vote M z = ‖leftMap M z‖^2 - ‖rightMap M z‖^2 := rfl
  simp only [gain,v,mul_sub,sum_sub_distrib]
  rw [sub_sub_sub_comm,weighted,weighted]

omit [FiniteDimensional ℂ H] in
lemma vote_le (M : H →ₗᵢ[ℂ] Double K) {u : H} (hu : ‖u‖=1) : |vote M u| ≤ 1 := by
  have e := WithLp.prod_norm_sq_eq_of_L2 (M u)
  rw [M.norm_map,hu,one_pow] at e
  unfold vote
  exact abs_le.mpr ⟨by linarith [sq_nonneg ‖(M u).fst‖],by linarith [sq_nonneg ‖(M u).snd‖]⟩

theorem upper (M : H →ₗᵢ[ℂ] Double K) (x : I → H) (y : J → H) : gain M x y ≤ distance x y := by
  rw [formula,distance]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply sum_le_sum;intro i _
  apply le_trans (le_abs_self _)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (vote_le M ((modes x y).orthonormal.1 i))

abbrev Output (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] := EuclideanSpace ℂ (Idx H)
def select (d : Idx H → ℝ) (z : Output H) : Double (Output H) :=
  both (WithLp.toLp 2 (fun i => if 0 ≤ d i then z i else 0))
    (WithLp.toLp 2 (fun i => if 0 ≤ d i then 0 else z i))

def split (d : Idx H → ℝ) : Output H →ₗᵢ[ℂ] Double (Output H) where
  toFun := select d
  map_add' := by
    intro u v;apply WithLp.ofLp_injective 2;apply Prod.ext <;>
      ext i <;> by_cases h : 0 ≤ d i <;> simp [select,both,h]
  map_smul' := by
    intro u v;apply WithLp.ofLp_injective 2;apply Prod.ext <;>
      ext i <;> by_cases h : 0 ≤ d i <;> simp [select,both,h]
  norm_map' z := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖select d z‖^2 = _
    rw [select,both_norm,PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,
      ← sum_add_distrib]
    apply sum_congr rfl;intro i _;by_cases h : 0 ≤ d i <;> simp [h]

def optimal (x : I → H) (y : J → H) : H →ₗᵢ[ℂ] Double (Output H) :=
  (split (eigen x y)).comp (modes x y).repr.toLinearIsometry

lemma spectral_vote (x : I → H) (y : J → H) (i : Idx H) :
    eigen x y i * vote (optimal x y) (modes x y i) = |eigen x y i| := by
  let d := eigen x y
  let z : Output H := EuclideanSpace.single i 1
  have a : optimal x y (modes x y i) = select d z := by
    change select d ((modes x y).repr (modes x y i)) = _
    rw [OrthonormalBasis.repr_self]
  rw [vote,a]
  change d i * (‖(select d z).fst‖^2 - ‖(select d z).snd‖^2) = |d i|
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,← sum_sub_distrib,sum_eq_single i]
  · by_cases h : 0 ≤ d i
    · simp [select,both,z,h,abs_of_nonneg h]
    · simp [select,both,z,h,abs_of_neg (lt_of_not_ge h)]
  · intro j _ ne; simp [select,both,z,ne]
  · simp

theorem attained (x : I → H) (y : J → H) : gain (optimal x y) x y = distance x y := by
  simp only [formula,spectral_vote,distance]

theorem helstrom (x : I → H) (y : J → H) :
    IsGreatest {a | ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
      (M : H →ₗᵢ[ℂ] Double K), a = gain M x y} (distance x y) := by
  refine ⟨⟨Output H,inferInstance,inferInstance,optimal x y,(attained x y).symm⟩,?_⟩
  rintro _ ⟨K,_,_,M,rfl⟩
  exact upper M x y

end Quantum.Spin.Spectral

end

/-! ## Keys -/

noncomputable section
open Real Set Finset
namespace Quantum.Spin.Spectral
variable {I J H K L : Type} [Fintype I] [Fintype J] [Fintype L]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

def displayed (x : L → I → H) (y : L → J → H) := ∑ l, distance (x l) (y l)

theorem classical_register (x : L → I → H) (y : L → J → H) :
    IsGreatest {a | ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
      (M : L → H →ₗᵢ[ℂ] Double K), a = ∑ l, gain (M l) (x l) (y l)} (displayed x y) := by
  refine ⟨⟨Output H,inferInstance,inferInstance,fun l => optimal (x l) (y l),?_⟩,?_⟩
  · simp only [displayed,attained]
  · rintro _ ⟨K,_,_,M,rfl⟩
    exact sum_le_sum fun _ _ => upper _ _ _

omit [FiniteDimensional ℂ H] in
lemma reroute (M : H →ₗᵢ[ℂ] Double K) (U : H ≃ₗᵢ[ℂ] H) {p : ℝ} (hp : 0 ≤ p)
    (x : I → H) (y : J → H) :
    gain M (fun i => amp p (U (x i))) (fun j => amp p (U (y j))) =
      p * gain (M.comp U.toLinearIsometry) x y := by
  have a (z : H) : vote M (U z) = vote (M.comp U.toLinearIsometry) z := rfl
  simp only [gain,vote_amp M hp,a,← mul_sum];ring

theorem conjugate (U : H ≃ₗᵢ[ℂ] H) {p : ℝ} (hp : 0 ≤ p) (x : I → H) (y : J → H) :
    distance (fun i => amp p (U (x i))) (fun j => amp p (U (y j))) = p * distance x y := by
  apply le_antisymm
  · rw [← attained,reroute _ U hp x y]
    exact mul_le_mul_of_nonneg_left (upper _ _ _) hp
  · let M := (optimal x y).comp U.symm.toLinearIsometry
    have h : M.comp U.toLinearIsometry = optimal x y := by
      ext z : 1
      change optimal x y (U.symm (U z)) = _
      rw [U.symm_apply_apply]
    have k := upper M (fun i => amp p (U (x i))) (fun j => amp p (U (y j)))
    rwa [reroute _ U hp x y,h,attained] at k

/-- An accessible random key preserves all discrimination power. -/
theorem retained_key (p : L → ℝ) (hp : ∀ l, 0 ≤ p l) (total : ∑ l, p l = 1)
    (U : L → H ≃ₗᵢ[ℂ] H) (x : I → H) (y : J → H) :
    displayed (fun l i => amp (p l) (U l (x i))) (fun l j => amp (p l) (U l (y j))) =
      distance x y := by
  unfold displayed
  simp_rw [fun l => conjugate (U l) (hp l) x y]
  rw [← sum_mul,total,one_mul]

end Quantum.Spin.Spectral

end
