import Quantum.Adaptive.Geometry.GainContinuity
import Quantum.Memory.Individual.Individual
import Quantum.Memory.Sharing.SharingForms

noncomputable section
open Finset Set Quantum.Individual Quantum.Sharing
open scoped InnerProductSpace
namespace Quantum.Height
variable {E F I K : Type} [Fintype I] [Fintype K] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

def space (A : Channel I E F) := Submodule.span ℂ (Set.range A.A)

def amplify (a : E →ₗ[ℂ] F) : Ref K E →ₗ[ℂ] Ref K F where
  toFun x := vec (a ∘ x.ofLp)
  map_add' := by intros; ext i; simp [vec]
  map_smul' := by intros; ext i; simp [vec]

def after (A : Channel I E F) (p : Ref K F → ℝ) (x : Ref K E) := ∑ i, p (amplify (A.A i) x)

lemma amplify_total (A : Channel I E F) (x : Ref K E) :
    ∑ i, ‖amplify (A.A i) x‖^2 = ‖x‖^2 := by
  simp only [amplify,LinearMap.coe_mk,AddHom.coe_mk,vec_mass,mass,Function.comp_apply]
  rw [sum_comm,PiLp.norm_sq_eq_of_L2]
  exact sum_congr rfl (fun _ _ => A.total _)

lemma after_good (A : Channel I E F) {p : Ref K F → ℝ} (hp : Good p) : Good (after A p) := by
  have f : Form (after A p) := by
    obtain ⟨G,_,_,_,V,h⟩ := hp.form
    let W : Ref K E →ₗ[ℂ] Ref I G :=
      { toFun := fun x => vec (fun i => V (amplify (A.A i) x))
        map_add' := by intros; ext i; simp [vec]
        map_smul' := by intros; ext i; simp [vec] }
    refine ⟨_,inferInstance,inferInstance,inferInstance,W,fun x => ?_⟩
    change after A p x = ‖W x‖^2
    rw [PiLp.norm_sq_eq_of_L2]
    exact sum_congr rfl (fun i _ => h _)
  exact ⟨f.effect (fun x => (sum_le_sum (s := univ) (fun i _ => hp.le (amplify (A.A i) x))).trans_eq
    (amplify_total A x)),f⟩

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]

theorem coefficients (A : Channel I E F) : ∃ C : ℝ, 0 < C ∧ ∀ a ∈ space A,
    ∃ c : I → ℂ, ∑ i, c i • A.A i = a ∧ (∑ i, ‖c i‖^2) ≤ C * mass (a ∘ tags ⊤) := by
  let L : Ref I ℂ →ₗ[ℂ] (E →ₗ[ℂ] F) :=
    { toFun := fun x => ∑ i, x.ofLp i • A.A i
      map_add' := by intros; simp [add_smul,sum_add_distrib]
      map_smul' := by intros; simp [mul_smul,smul_sum] }
  obtain ⟨r,hr⟩ := LinearMap.exists_rightInverse_of_surjective L.rangeRestrict L.range_rangeRestrict
  let T := (applied (tags (⊤ : Submodule ℂ E))).comp L.range.subtype
  have kill (x : L.range) (h : T x = 0) : r x = 0 := by
    have e : x = 0 := by
      apply Subtype.ext
      ext u
      exact tags_zero ⊤ x.val (fun i => congrArg (fun z => z.ofLp i) h) u trivial
    rw [e,map_zero]
  obtain ⟨C,p,b⟩ := factor_estimate T r kill
  refine ⟨C,p,fun a ha => ?_⟩
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp ha
  let u : L.range := ⟨a,vec c,hc⟩
  refine ⟨(r u).ofLp,congrArg Subtype.val (LinearMap.congr_fun hr u),?_⟩
  have q := b u
  change ‖r u‖^2 ≤ C * ‖vec (a ∘ tags ⊤)‖^2 at q
  rw [vec_mass,PiLp.norm_sq_eq_of_L2] at q
  exact q

def Controlled (A : Channel I E F) (C : ℝ) := ∀ (K : Type) [Fintype K] (p : Ref K F → ℝ),
  Good p → ∀ (x : K → E), ∀ a ∈ space A,
    p (vec (a ∘ x)) ≤ C * mass (a ∘ tags ⊤) * after A p (vec x)

theorem controlled (A : Channel I E F) : ∃ C : ℝ, 0 < C ∧ Controlled A C := by
  obtain ⟨C,hC,k⟩ := coefficients A
  refine ⟨C,hC,?_⟩
  intro K _ p hp x a ha
  obtain ⟨c,hc,d⟩ := k a ha
  obtain ⟨G,_,_,_,V,h⟩ := hp.form
  let y := fun i => V (amplify (A.A i) (vec x))
  have eq : V (vec (a ∘ x)) = ∑ i, c i • y i := by
    change V (applied x a) = _
    rw [← hc,map_sum,map_sum]
    simp only [map_smul]; rfl
  have b : after A p (vec x) = ∑ i, ‖y i‖^2 := sum_congr rfl fun i _ => h _
  rw [h,eq,b]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_smul]
  exact (sum_mul_sq_le_sq_mul_sq univ (fun i => ‖c i‖) (fun i => ‖y i‖)).trans
    (mul_le_mul_of_nonneg_right d (sum_nonneg fun _ _ => sq_nonneg _))

end Quantum.Height
