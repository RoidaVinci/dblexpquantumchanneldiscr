import Quantum.Foundations.Common
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

noncomputable section
open Finset Set MeasureTheory Filter
namespace Quantum.Quadrature

variable {Ω V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- All finite conical combinations of actual values in a specified set. -/
def sums (f : Ω → V) (S : Set Ω) : Set V :=
  {v | ∃ (I : Type) (_ : Fintype I) (w : I → ℝ) (z : I → Ω),
    (∀ i, 0 ≤ w i) ∧ (∀ i, z i ∈ S) ∧ ∑ i, w i • f (z i) = v}

lemma zero_mem (f : Ω → V) (S : Set Ω) : 0 ∈ sums f S :=
  ⟨Empty,inferInstance,Empty.elim,Empty.elim,fun i => i.elim,fun i => i.elim,by simp⟩

lemma value_mem (f : Ω → V) {S : Set Ω} {x : Ω} (h : x ∈ S) : f x ∈ sums f S :=
  ⟨Unit,inferInstance,fun _ => 1,fun _ => x,fun _ => zero_le_one,fun _ => h,by simp⟩

lemma scale_mem {f : Ω → V} {S : Set Ω} {v : V} (h : v ∈ sums f S) {a : ℝ} (ha : 0 ≤ a) :
    a • v ∈ sums f S := by
  obtain ⟨I,_,w,z,p,s,rfl⟩ := h
  exact ⟨I,inferInstance,fun i => a*w i,z,fun i => mul_nonneg ha (p i),s,
    by simp only [smul_sum,mul_smul]⟩

lemma convex_sums (f : Ω → V) (S : Set Ω) : Convex ℝ (sums f S) := by
  intro x hx y hy a b ha hb _
  obtain ⟨I,_,w,z,p,s,h⟩ := scale_mem hx ha
  obtain ⟨J,_,u,t,q,r,k⟩ := scale_mem hy hb
  refine ⟨I ⊕ J,inferInstance,Sum.elim w u,Sum.elim z t,?_,?_,?_⟩
  · rintro (i|j)
    · exact p i
    · exact q j
  · rintro (i|j)
    · exact s i
    · exact r j
  · rw [Fintype.sum_sum_type]
    exact congrArg₂ (· + ·) h k

variable [MeasurableSpace Ω] {μ : Measure Ω} [FiniteDimensional ℝ V]

def Spanning (f : Ω → V) (μ : Measure Ω) := ∀ W : Submodule ℝ V,
  (∀ᵐ x ∂μ, f x ∈ W) → W = ⊤

theorem full_integral {f : Ω → V} (hf : Integrable f μ) (span : Spanning f μ)
    {S : Set Ω} (hS : ∀ᵐ x ∂μ, x ∈ S) : (∫ x, f x ∂μ) ∈ sums f S := by
  let C := sums f S
  have cc := convex_sums f S
  have z : (0 : V) ∈ C := zero_mem f S
  have top : vectorSpan ℝ C = ⊤ := by
    apply span
    filter_upwards [hS] with x hx
    simpa only [vsub_eq_sub,sub_zero] using vsub_mem_vectorSpan ℝ (value_mem f hx) z
  have inside : (interior C).Nonempty := by
    apply cc.interior_nonempty_iff_affineSpan_eq_top.mpr
    apply (AffineSubspace.direction_eq_top_iff_of_nonempty ⟨0,subset_affineSpan ℝ C z⟩).mp
    rw [direction_affineSpan,top]
  by_contra out
  obtain ⟨L,ne,bound⟩ := geometric_hahn_banach_of_nonempty_interior_point cc
    (fun h => out (interior_subset h)) inside
  have b := bound 0 z
  rw [map_zero] at b
  have nn : 0 ≤ᵐ[μ] (fun x => -L (f x)) := by
    filter_upwards [hS] with x hx
    change 0 ≤ -L (f x)
    apply neg_nonneg.mpr
    by_contra! pos
    let a := (L (∫ y, f y ∂μ) + 1)/L (f x)
    have u := bound _ (scale_mem (value_mem f hx) (show 0 ≤ a by unfold a; positivity))
    rw [map_smul,smul_eq_mul,show a*L (f x) = L (∫ y, f y ∂μ) + 1 from
      div_mul_cancel₀ _ pos.ne'] at u
    linarith
  have ae : (fun x => -L (f x)) =ᵐ[μ] 0 := by
    apply (integral_eq_zero_iff_of_nonneg_ae nn (L.integrable_comp hf).neg).mp
    apply le_antisymm _ (integral_nonneg_of_ae nn)
    rw [integral_neg,L.integral_comp_comm hf]
    exact neg_nonpos.mpr b
  have ker : LinearMap.ker L.toLinearMap = ⊤ := by
    apply span
    filter_upwards [ae] with x hx
    exact LinearMap.mem_ker.mpr (neg_eq_zero.mp hx)
  exact ne (by ext x; exact LinearMap.mem_ker.mp (show x ∈ LinearMap.ker L.toLinearMap by simp [ker]))

omit [FiniteDimensional ℝ V] in
theorem minimal (f : Ω → V) (μ : Measure Ω) :
    ∃ W : Submodule ℝ V, (∀ᵐ x ∂μ, f x ∈ W) ∧
      ∀ U : Submodule ℝ V, (∀ᵐ x ∂μ, f x ∈ U) → Module.finrank ℝ W ≤ Module.finrank ℝ U := by
  classical
  have ex : ∃ d : ℕ, ∃ W : Submodule ℝ V, (∀ᵐ x ∂μ, f x ∈ W) ∧ Module.finrank ℝ W = d :=
    ⟨_,⊤,Eventually.of_forall fun _ => trivial,rfl⟩
  obtain ⟨W,hW,w⟩ := Nat.find_spec ex
  refine ⟨W,hW,fun U hU => ?_⟩
  rw [w]
  exact Nat.find_min' ex ⟨U,hU,rfl⟩

/-- An integrable finite-dimensional vector has an exact finite positive
quadrature. Points may be restricted to any specified full-measure set.
The measure need not be finite. -/
theorem integral_mem {f : Ω → V} (hf : Integrable f μ) {S : Set Ω} (hS : ∀ᵐ x ∂μ, x ∈ S) :
    (∫ x, f x ∂μ) ∈ sums f S := by
  obtain ⟨W,hW,least⟩ := minimal f μ
  obtain ⟨r,hr⟩ := LinearMap.exists_leftInverse_of_injective W.subtype
    (LinearMap.ker_eq_bot.mpr W.subtype_injective)
  let P := LinearMap.toContinuousLinearMap r
  let g := fun x => P (f x)
  have hg : Integrable g μ := P.integrable_comp hf
  have eq (x : Ω) (h : f x ∈ W) : W.subtypeL (g x) = f x :=
    congrArg W.subtype (LinearMap.congr_fun hr ⟨f x,h⟩)
  have span : Spanning g μ := by
    intro U hu
    have c : ∀ᵐ x ∂μ, f x ∈ U.map W.subtype := by
      filter_upwards [hu,hW] with x u w
      exact ⟨g x,u,eq x w⟩
    exact Submodule.eq_top_of_finrank_eq
      (U.finrank_le.antisymm ((least _ c).trans (Submodule.finrank_map_le _ _)))
  have hs : ∀ᵐ x ∂μ, x ∈ S ∩ {x | f x ∈ W} := hS.and hW
  obtain ⟨I,_,w,z,p,s,k⟩ := full_integral hg span hs
  refine ⟨I,inferInstance,w,z,p,fun i => (s i).1,?_⟩
  calc
    _ = W.subtypeL (∑ i, w i • g (z i)) := by
      rw [map_sum]
      exact sum_congr rfl fun i _ => by rw [map_smul,eq _ (s i).2]
    _ = ∫ x, f x ∂μ := by
      rw [k,← W.subtypeL.integral_comp_comm hg]
      exact integral_congr_ae (hW.mono eq)

end Quantum.Quadrature
