import Quantum.Adaptive.Records.ContinuousForms
import Quantum.Adaptive.General.General

noncomputable section
open Finset Set Real MeasureTheory Filter Quantum.Sharing Quantum.Individual Quantum.Height
open scoped InnerProductSpace
namespace Quantum.General

variable {Ω E F G H I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  {A : Channel I E F} {B : Channel J E F} {m n : ℕ} {phase : Bool}

omit [FiniteDimensional ℂ G] [FiniteDimensional ℂ H] in
lemma record_gram (T : K → G →ₗ[ℂ] H) (norm : ∀ x, ∑ k, ‖T k x‖^2 = ‖x‖^2) (x y : G) :
    ∑ k, (⟪T k x,T k y⟫_ℂ).re = (⟪x,y⟫_ℂ).re := by
  have z := norm (x+y)
  simp only [map_add,@norm_add_sq ℂ,sum_add_distrib,← mul_sum,norm] at z
  change ‖x‖^2 + 2*(∑ k, (⟪T k x,T k y⟫_ℂ).re) + ‖y‖^2 =
    ‖x‖^2 + 2*(⟪x,y⟫_ℂ).re + ‖y‖^2 at z
  linarith only [z]

omit [FiniteDimensional ℂ G] [FiniteDimensional ℂ H] in
lemma weighted_cost (T : G →ₗ[ℂ] H) {p : H → ℝ} (h : Form p) {w : ℝ} (hw : 0 ≤ w) (x : G) :
    p (((↑(√w):ℂ) • T) x) = w*p (T x) := by
  obtain ⟨D,_,_,_,L,l⟩ := h
  simp [l,norm_smul,mul_pow,sq_abs,sq_sqrt hw]

/-- A classical instrument refined to individual Kraus outcomes. Only the
three scalar integrands for each input must be integrable. -/
structure Instrument (μ : Measure Ω) (T : Ω → G →ₗ[ℂ] H) (a b : Ω → H → ℝ) : Prop where
  mass : ∀ x, Integrable (fun ω => ‖T ω x‖^2) μ
  left : ∀ x, Integrable (fun ω => a ω (T ω x)) μ
  right : ∀ x, Integrable (fun ω => b ω (T ω x)) μ
  norm : ∀ x, ∫ ω, ‖T ω x‖^2 ∂μ = ‖x‖^2
  effects : ∀ᵐ ω ∂μ, Form (a ω) ∧ Form (b ω)

variable {T : Ω → G →ₗ[ℂ] H} {a b : Ω → H → ℝ}

omit [FiniteDimensional ℂ G] [FiniteDimensional ℂ H] in
theorem Instrument.of_good
    (norm : ∀ x, ∫ ω, ‖T ω x‖^2 ∂μ = ‖x‖^2)
    (h : ∀ᵐ ω ∂μ, Good (a ω) ∧ Good (b ω))
    (l : ∀ x, AEStronglyMeasurable (fun ω => a ω (T ω x)) μ)
    (r : ∀ x, AEStronglyMeasurable (fun ω => b ω (T ω x)) μ) : Instrument μ T a b := by
  have v (x : G) : Integrable (fun ω => ‖T ω x‖^2) μ := by
    by_cases e : x = 0
    · simp [e]
    by_contra k
    have z := norm x
    rw [integral_undef k] at z
    exact (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr e)).ne z
  refine ⟨v,fun x => ?_,fun x => ?_,norm,h.mono (fun _ p => ⟨p.1.form,p.2.form⟩)⟩
  · exact (v x).mono_nonneg (l x) (h.mono fun _ p => p.1.nn _) (h.mono fun _ p => p.1.le _)
  · exact (v x).mono_nonneg (r x) (h.mono fun _ p => p.2.nn _) (h.mono fun _ p => p.2.le _)

/-- The same finite set of classical outcomes preserves normalization and
both integrated continuation costs as functions on the whole input space. -/
theorem Instrument.sample (h : Instrument μ T a b) {S : Set Ω} (s : ∀ᵐ ω ∂μ, ω ∈ S) :
    ∃ (L : Type) (_ : Fintype L) (z : L → Ω) (U : L → G →ₗ[ℂ] H),
      (∀ k, z k ∈ S) ∧ (∀ x, ∑ k, ‖U k x‖^2 = ‖x‖^2) ∧
      (∀ x, ∑ k, a (z k) (U k x) = ∫ ω, a ω (T ω x) ∂μ) ∧
      (∀ x, ∑ k, b (z k) (U k x) = ∫ ω, b ω (T ω x) ∂μ) := by
  let q : Ω → Option Bool → G → ℝ := fun ω i x => match i with
    | none => ‖T ω x‖^2
    | some false => a ω (T ω x)
    | some true => b ω (T ω x)
  let R := S ∩ {ω | Form (a ω) ∧ Form (b ω)}
  have good (ω) (hw : ω ∈ R) : ∀ j, Form (q ω j) := by
    rintro (_|(_|_))
    · exact Form.sq (T ω)
    · exact hw.2.1.comp (T ω)
    · exact hw.2.2.comp (T ω)
  have integ : ∀ j x, Integrable (fun ω => q ω j x) μ := by
    rintro (_|(_|_)) x
    · exact h.mass x
    · exact h.left x
    · exact h.right x
  have valid : ∀ᵐ ω ∂μ, ω ∈ R := s.and h.effects
  obtain ⟨L,_,w,z,p,r,d⟩ := Quadrature.form_samples good integ valid
  let U := fun k => ((↑(√(w k)):ℂ) • T (z k))
  refine ⟨L,inferInstance,z,U,fun k => (r k).1,?_,?_,?_⟩
  · intro x
    refine Eq.trans ?_ ((d none x).trans (h.norm x))
    apply sum_congr rfl
    intro k _
    simp [U,norm_smul,mul_pow,sq_abs,sq_sqrt (p k),q]
  · intro x
    exact (sum_congr rfl fun k _ => weighted_cost _ (r k).2.1 (p k) x).trans (d (some false) x)
  · intro x
    exact (sum_congr rfl fun k _ => weighted_cost _ (r k).2.2 (p k) x).trans (d (some true) x)

theorem Tree.integral_record (h : Instrument μ T a b)
    (cont : ∀ᵐ ω ∂μ, Tree A B m H n phase (a ω) (b ω)) :
    Tree A B m G n phase (fun x => ∫ ω, a ω (T ω x) ∂μ) (fun x => ∫ ω, b ω (T ω x) ∂μ) := by
  obtain ⟨L,_,z,U,p,u,l,r⟩ := h.sample (S := {ω | Tree A B m H n phase (a ω) (b ω)}) cont
  have tree := Tree.record (fun i => U i) (fun i => a (z i)) (fun i => b (z i)) u
    (record_gram U u) (fun i => show Tree A B m H n phase (a (z i)) (b (z i)) from p i)
  rw [← funext l,← funext r]
  exact tree

end Quantum.General
