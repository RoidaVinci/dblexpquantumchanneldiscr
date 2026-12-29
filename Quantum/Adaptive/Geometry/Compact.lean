import Quantum.Adaptive.Geometry.Compress

noncomputable section
open Finset Set
open scoped InnerProductSpace
namespace Quantum.Height
variable {E F I : Type} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

lemma scale_mass (x : I → E) (c : ℂ) : mass (c • x) = ‖c‖^2 * mass x := by
  simp [mass,norm_smul,mul_pow,mul_sum]

omit [Fintype I] in
lemma scale_apply (a : E →ₗ[ℂ] F) (x : I → E) (c : ℂ) : a ∘ (c • x) = c • (a ∘ x) := by
  funext i; simp

lemma feasible_scale {A B : Space E F} {δ : ℝ} {x y : I → E} (h : feasible A B δ x y)
    (c d : ℂ) : feasible A B δ (c • x) (d • y) := by
  intro a ha b hb
  have ea : a ∘ (c • x) = (c • a) ∘ x := by funext i; simp
  have eb : b ∘ (d • y) = (d • b) ∘ y := by funext i; simp
  rw [ea,eb]
  exact h (c • a) (A.smul_mem c ha) (d • b) (B.smul_mem d hb)

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]

def candidates (A B : Space E F) (δ : ℝ) : Set ((Size E → E) × (Size E → E)) :=
  {z | mass z.1 = 1 ∧ mass z.2 = 1 ∧ feasible A B δ z.1 z.2}

theorem normalize {A B : Space E F} {δ v : ℝ} (hv : v ∈ deficits A B δ) :
    ∃ z ∈ candidates A B δ, mass (z.1-z.2)/2 = v := by
  obtain ⟨K,f,x,y,p,e,h,d⟩ := hv
  obtain ⟨u,w,eu,ew,eq,fe⟩ := compress h
  let c := (↑(Real.sqrt (mass x)):ℂ)⁻¹
  have a : ‖c‖^2 = (mass x)⁻¹ := by
    rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,inv_pow,sq_abs,Real.sq_sqrt p.le]
  refine ⟨(c • u,c • w),⟨?_,?_,feasible_scale fe c c⟩,?_⟩
  · rw [scale_mass,a,eu,inv_mul_cancel₀ p.ne']
  · rw [scale_mass,a,ew,← e,inv_mul_cancel₀ p.ne']
  · change mass (c • u-c • w)/2 = v
    rw [← smul_sub,scale_mass,a,eq,d]
    field_simp

omit [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] in
lemma continuous_mass : Continuous (mass (E := E) (K := I)) := by
  unfold mass; fun_prop

omit [FiniteDimensional ℂ F] in
lemma closed_feasible (A B : Space E F) (δ : ℝ) :
    IsClosed {z : (I → E) × (I → E) | feasible A B δ z.1 z.2} := by
  unfold feasible
  simp only [Set.ofPred_forall]
  apply isClosed_iInter; intro a
  apply isClosed_iInter; intro _
  apply isClosed_iInter; intro b
  apply isClosed_iInter; intro _
  have l : Continuous (fun z : (I → E) × (I → E) => a ∘ z.1) :=
    continuous_pi fun i => a.continuous_of_finiteDimensional.comp ((continuous_apply i).comp continuous_fst)
  have r : Continuous (fun z : (I → E) × (I → E) => b ∘ z.2) :=
    continuous_pi fun i => b.continuous_of_finiteDimensional.comp ((continuous_apply i).comp continuous_snd)
  exact isClosed_le (continuous_const.mul ((continuous_mass.comp l).add (continuous_mass.comp r)))
    (continuous_mass.comp (l.sub r))

omit [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] in
lemma mass_unit {x : I → E} (e : mass x = 1) : ‖x‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  have t : ‖x i‖^2 ≤ mass x := single_le_sum (f := fun j => ‖x j‖^2) (fun _ _ => sq_nonneg _) (mem_univ i)
  nlinarith

omit [FiniteDimensional ℂ F] in
theorem compact_candidates (A B : Space E F) (δ : ℝ) : IsCompact (candidates A B δ) := by
  let _ := FiniteDimensional.proper ℂ E
  have p := isCompact_closedBall (0 : Size E → E) 1
  refine (p.prod p).of_isClosed_subset ?_ ?_
  · exact (isClosed_eq (continuous_mass.comp continuous_fst) continuous_const).inter
      ((isClosed_eq (continuous_mass.comp continuous_snd) continuous_const).inter (closed_feasible A B δ))
  · rintro ⟨u,v⟩ ⟨a,b,_⟩
    exact ⟨by simpa using mass_unit a,by simpa using mass_unit b⟩

theorem attained {A B : Space E F} {s : ℝ} (e : (deficits A B (1-s)).Nonempty) :
    ∃ u v : Size E → E, mass u = 1 ∧ mass v = 1 ∧ feasible A B (1-s) u v ∧
      (dot u v).re = gain A B s := by
  obtain ⟨z,hz,_⟩ := normalize e.choose_spec
  obtain ⟨⟨u,v⟩,⟨a,b,f⟩,h⟩ := (compact_candidates A B (1-s)).exists_isMinOn ⟨z,hz⟩
    (f := fun z => mass (z.1-z.2)/2)
    ((continuous_mass.comp (continuous_fst.sub continuous_snd)).div_const _).continuousOn
  have t : IsLeast (deficits A B (1-s)) (mass (u-v)/2) := by
    refine ⟨⟨Size E,inferInstance,u,v,by rw [a];norm_num,a.trans b.symm,f,by rw [a];ring⟩,?_⟩
    intro r hr
    obtain ⟨w,hw,ew⟩ := normalize hr
    exact (h hw).trans_eq ew
  refine ⟨u,v,a,b,f,?_⟩
  rw [gain,t.csInf_eq,vec_diff,a,b,dot]
  ring

end Quantum.Height
