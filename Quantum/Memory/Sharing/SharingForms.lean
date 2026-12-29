import Quantum.Memory.Sharing.SharingProduct

noncomputable section
open Finset Real Set Quantum.Qubit
open scoped InnerProductSpace ComplexConjugate
namespace Quantum.Sharing

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

def Form (p : E → ℝ) : Prop :=
  ∃ (G : Type) (_ : NormedAddCommGroup G) (_ : InnerProductSpace ℂ G) (_ : FiniteDimensional ℂ G)
    (V : E →ₗ[ℂ] G), ∀ x, p x = ‖V x‖^2

lemma Form.sq [FiniteDimensional ℂ F] (V : E →ₗ[ℂ] F) : Form (fun x => ‖V x‖^2) :=
  ⟨F,inferInstance,inferInstance,inferInstance,V,fun _ => rfl⟩

lemma Form.comp {p : F → ℝ} (h : Form p) (W : E →ₗ[ℂ] F) : Form (fun x => p (W x)) := by
  obtain ⟨G,_,_,_,V,v⟩ := h
  exact ⟨G,inferInstance,inferInstance,inferInstance,V.comp W,fun x => v _⟩

lemma Form.scale {p : E → ℝ} (h : Form p) {d : ℝ} (hd : 0 ≤ d) : Form (fun x => d*p x) := by
  obtain ⟨G,_,_,_,V,v⟩ := h
  refine ⟨G,inferInstance,inferInstance,inferInstance,(↑(√d):ℂ) • V,fun x => ?_⟩
  simp [v,norm_smul,mul_pow,sq_abs,sq_sqrt hd]

lemma Form.add {p q : E → ℝ} (hp : Form p) (hq : Form q) : Form (fun x => p x+q x) := by
  obtain ⟨G,_,_,_,U,u⟩ := hp
  obtain ⟨H,_,_,_,V,v⟩ := hq
  let W : E →ₗ[ℂ] WithLp 2 (G × H) :=
    { toFun := fun x => WithLp.toLp 2 (U x,V x)
      map_add' := by intros; apply WithLp.ofLp_injective 2; simp
      map_smul' := by intros; apply WithLp.ofLp_injective 2; simp }
  refine ⟨_,inferInstance,inferInstance,inferInstance,W,fun x => ?_⟩
  change p x + q x = ‖W x‖^2
  rw [u,v,WithLp.prod_norm_sq_eq_of_L2]; rfl

lemma Form.effect {p : E → ℝ} (h : Form p) (le : ∀ x, p x ≤ ‖x‖^2) : Effect p := by
  obtain ⟨G,_,_,_,V,v⟩ := h
  refine ⟨fun x => by rw [v];positivity,le,fun c x => ?_,fun x hx c y => ?_⟩
  · simp [v,norm_smul,mul_pow]
  · simp [v] at hx
    simp [v,hx]

theorem Form.diagonal [FiniteDimensional ℂ E] {p : E → ℝ} (h : Form p) :
    Nonempty (Diagonal (Fin (Module.finrank ℂ E)) p) := by
  obtain ⟨G,_,_,_,V,v⟩ := h
  let T := (LinearMap.adjoint V).comp V
  have t : T.IsSymmetric := V.isSymmetric_adjoint_comp_self
  let A := t.eigenvectorBasis rfl
  let d := t.eigenvalues rfl
  have q (x : E) : ⟪x,T x⟫_ℂ = (↑(p x):ℂ) := by
    rw [v]; simp [T,LinearMap.adjoint_inner_right,inner_self_eq_norm_sq_to_K]
  refine ⟨A,d,fun i => ?_,fun x => ?_⟩
  · have y := q (A i)
    rw [show T (A i) = (d i:ℂ) • A i from t.apply_eigenvectorBasis rfl i,
      inner_smul_right,inner_self_eq_norm_sq_to_K,A.orthonormal.1 i,v] at y
    simp at y
    have e : d i = ‖V (A i)‖^2 := by exact_mod_cast y
    rw [e]; positivity
  · let z := synth A x
    have e (i) : A.repr (T z) i = (d i:ℂ) * x i := by
      rw [show A.repr (T z) i = (d i:ℂ) * A.repr z i from t.eigenvectorBasis_apply_self_apply rfl z i]
      simp [z,synth]
    have f (i) : A.repr z i = x i := by simp [z,synth]
    apply Complex.ofReal_injective
    rw [← q z,← A.repr.inner_map_map,PiLp.inner_apply,energy,Complex.ofReal_sum]
    apply sum_congr rfl
    intro i _
    rw [e,f,RCLike.inner_apply,mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,
        Complex.ofReal_mul]

def leftMap (T : E →ₗᵢ[ℂ] Double F) : E →ₗ[ℂ] F where
  toFun x := (T x).fst
  map_add' := by simp
  map_smul' := by simp

def rightMap (T : E →ₗᵢ[ℂ] Double F) : E →ₗ[ℂ] F where
  toFun x := (T x).snd
  map_add' := by simp
  map_smul' := by simp

structure Good (p : E → ℝ) : Prop extends Effect p where
  form : Form p

end Quantum.Sharing
