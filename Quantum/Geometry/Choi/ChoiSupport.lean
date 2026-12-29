import Quantum.Adaptive.Exponential.Exponential

noncomputable section
open Finset Set Quantum.Individual Quantum.Height
open scoped InnerProductSpace ComplexConjugate
namespace Quantum.Choi

variable {E F V I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

def columns (v : I → V) : Ref I ℂ →ₗ[ℂ] V where
  toFun z := ∑ i, z.ofLp i • v i
  map_add' := by intros; simp [add_smul,sum_add_distrib]
  map_smul' := by intros; simp [smul_sum,mul_smul]

omit [FiniteDimensional ℂ V] in
lemma columns_range (v : I → V) : (columns v).range = Submodule.span ℂ (Set.range v) := by
  ext x
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨z.ofLp,rfl⟩
  · rintro ⟨z,rfl⟩
    exact ⟨vec z,rfl⟩

lemma columns_adjoint (v : I → V) (x : V) :
    LinearMap.adjoint (columns v) x = vec (fun i => ⟪v i,x⟫_ℂ) := by
  apply ext_inner_left ℂ
  intro y
  rw [LinearMap.adjoint_inner_right,PiLp.inner_apply]
  simp only [columns,LinearMap.coe_mk,AddHom.coe_mk,sum_inner,inner_smul_left,RCLike.inner_apply]
  exact sum_congr rfl (fun _ _ => mul_comm _ _)

def gram (v : I → V) : V →L[ℂ] V :=
  LinearMap.toContinuousLinearMap ((columns v).comp (LinearMap.adjoint (columns v)))

lemma gram_apply (v : I → V) (x : V) : gram v x = ∑ i, ⟪v i,x⟫_ℂ • v i := by
  change columns v (LinearMap.adjoint (columns v) x) = _
  rw [columns_adjoint]
  rfl

lemma gram_range (v : I → V) : (gram v).toLinearMap.range = Submodule.span ℂ (Set.range v) :=
  (LinearMap.range_self_comp_adjoint (columns v)).trans (columns_range v)

lemma gram_symm (v : I → V) : (gram v).toLinearMap.IsSymmetric := by
  intro x y
  change ⟪gram v x,y⟫_ℂ = ⟪x,gram v y⟫_ℂ
  simp only [gram_apply,sum_inner,inner_sum,inner_smul_left,inner_smul_right,inner_conj_symm]
  exact sum_congr rfl fun _ _ => mul_comm _ _

def quad (T : V →L[ℂ] V) (x : V) := (⟪x,T x⟫_ℂ).re

lemma gram_quad (v : I → V) (x : V) : quad (gram v) x = ∑ i, ‖⟪x,v i⟫_ℂ‖^2 := by
  rw [quad,gram_apply,inner_sum,Complex.re_sum]
  apply sum_congr rfl
  intro i _
  rw [inner_smul_right,← inner_conj_symm x (v i),Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rw [Complex.ofReal_re,Complex.norm_conj]

theorem positive_gram (T : V →L[ℂ] V) (s : T.toLinearMap.IsSymmetric)
    (p : ∀ x, 0 ≤ quad T x) : ∃ v : Fin (Module.finrank ℂ V) → V, gram v = T := by
  let B := s.eigenvectorBasis rfl
  let d := s.eigenvalues rfl
  have act (i) : T (B i) = (d i : ℂ) • B i := s.apply_eigenvectorBasis rfl i
  have hd (i) : 0 ≤ d i := by
    have e := p (B i)
    rw [quad,act,inner_smul_right,B.inner_eq_ite,if_pos rfl,mul_one,Complex.ofReal_re] at e
    exact e
  let v := fun i => ((Real.sqrt (d i) : ℂ) • B i)
  refine ⟨v,ContinuousLinearMap.coe_injective (B.toBasis.ext (fun i => ?_))⟩
  change gram v (B i) = T (B i)
  rw [gram_apply,act,sum_eq_single i]
  · unfold v
    rw [inner_smul_left,Complex.conj_ofReal,B.inner_eq_ite,if_pos rfl,mul_one,smul_smul,
      ← sq,← Complex.ofReal_pow,Real.sq_sqrt (hd i)]
  · intro j _ ne
    simp only [v,inner_smul_left,B.inner_eq_ite,if_neg ne,mul_zero,zero_smul]
  · simp

abbrev Index (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] := Fin (Module.finrank ℂ E)

abbrev Joint (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] := Ref (Index E) F

def vectorize : (E →ₗ[ℂ] F) →ₗ[ℂ] Joint E F := applied (stdOrthonormalBasis ℂ E)

omit [FiniteDimensional ℂ F] in
lemma vectorize_injective : Function.Injective (vectorize (E := E) (F := F)) := by
  intro A B e
  apply (stdOrthonormalBasis ℂ E).toBasis.ext
  intro i
  exact congrArg (fun u => u.ofLp i) e

omit [FiniteDimensional ℂ F] in
lemma vectorize_surjective : Function.Surjective (vectorize (E := E) (F := F)) := by
  intro z
  let R := stdOrthonormalBasis ℂ E
  refine ⟨R.toBasis.constr ℂ z.ofLp,?_⟩
  ext i
  change (R.toBasis.constr ℂ z.ofLp) (R.toBasis i) = _
  rw [Module.Basis.constr_basis]

def matrix (A : Channel I E F) := gram (fun i => vectorize (A.A i))
def support (A : Channel I E F) := (matrix A).toLinearMap.range
def Full (A : Channel I E F) := support A = ⊤

theorem support_eq (A : Channel I E F) : support A = (space A).map vectorize := by
  rw [support,matrix,gram_range,space,Submodule.map_span,← Set.range_comp]
  rfl

variable {A : Channel I E F} {B : Channel J E F}

theorem support_le : support A ≤ support B ↔ space A ≤ space B := by
  rw [support_eq,support_eq,Submodule.map_le_map_iff_of_injective vectorize_injective]

theorem full_iff : Full A ↔ space A = ⊤ := by
  have h := (Submodule.map_top (vectorize (E:=E) (F:=F))).trans
    (LinearMap.range_eq_top.mpr vectorize_surjective)
  rw [Full,support_eq,← h]
  exact (Submodule.map_injective_of_injective vectorize_injective).eq_iff

theorem common_channel_level {C : Channel K E F} (p : support C ≤ support A)
    (q : support C ≤ support B) : level (space A) (space B) 1 = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  have e (i) : C.A i x = 0 := by
    have k : C.A i ∈ space C := Submodule.subset_span ⟨i,rfl⟩
    exact hx.2 ⟨(C.A i,C.A i),support_le.mp p k,support_le.mp q k,fun _ _ => rfl⟩
  have v := C.total x
  simp [e] at v
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp v.symm)

theorem no_common_channel (h : level (space A) (space B) 1 ≠ ⊥) (C : Channel K E F) :
    ¬ support C ≤ support A ⊓ support B := fun e =>
  h (common_channel_level (e.trans inf_le_left) (e.trans inf_le_right))

theorem full_level (h : Full A ∨ Full B) : level (space A) (space B) 1 = ⊥ := by
  rcases h with h|h
  · exact common_channel_level (C := B) (by rw [show support A = ⊤ from h]; exact le_top) le_rfl
  · exact common_channel_level (C := A) le_rfl (by rw [show support B = ⊤ from h]; exact le_top)

theorem full_height [Nontrivial E] (h : Full A ∨ Full B) : HasHeight (space A) (space B) 1 := by
  refine ⟨full_level h,?_⟩
  intro n hn
  cases n with
  | zero => exact (top_ne_bot (show (⊤ : Submodule ℂ E) = ⊥ from hn)).elim
  | succ n => exact Nat.succ_pos n

end Quantum.Choi
