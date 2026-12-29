import Quantum.Adaptive.Height.LayerSignal

noncomputable section
open Set
namespace Quantum.Height
variable {E F K I : Type} [Fintype K] [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

omit [Fintype K] [Fintype I] in
lemma apply_join (a : E →ₗ[ℂ] F) (r : ℝ) (u : I → E) (x : K → E) :
    a ∘ join r u x = join r (a ∘ u) (a ∘ x) := by
  funext i; cases i <;> simp [join]

omit [Fintype K] [Fintype I] in
lemma sub_join (r : ℝ) (u v : I → E) (x y : K → E) :
    join r u x - join r v y = join r (u-v) (x-y) := by
  funext i; cases i <;> simp [join,smul_sub]

theorem repair {A B : Space E F} {δ ε C : ℝ} (p : 0 < δ) (q : ε ≤ δ) (c : 0 < C)
    {x y : K → E} {u v : I → E} (f : feasible A B ε x y) (l : feasible A B (2*δ) u v)
    (h : ∀ a ∈ A, ∀ b ∈ B, mass (a ∘ x)+mass (b ∘ y) ≤ C*(mass (a ∘ u)+mass (b ∘ v))) :
    feasible A B δ (join (C*(δ-ε)/δ) u x) (join (C*(δ-ε)/δ) v y) := by
  let r := C*(δ-ε)/δ
  have t : 0 ≤ r := div_nonneg (mul_nonneg c.le (sub_nonneg.mpr q)) p.le
  have eq : r*δ = C*(δ-ε) := div_mul_cancel₀ _ p.ne'
  intro a ha b hb
  rw [apply_join,apply_join,sub_join,mass_join t,mass_join t,mass_join t]
  linarith only [f a ha b hb,mul_le_mul_of_nonneg_left (l a ha b hb) t,
    mul_le_mul_of_nonneg_left (h a ha b hb) (sub_nonneg.mpr q),
    congrArg (fun z => z*(mass (a ∘ u)+mass (b ∘ v))) eq]

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]

theorem reserve (A B : Space E F) (d : ℕ) :
    ∃ R : ℝ, 0 < R ∧ ∀ δ ∈ Ioc (0:ℝ) (1/4),
      ∃ (J : Type) (_ : Fintype J) (u v : J → E), mass u = mass v ∧ feasible A B (2*δ) u v ∧
      mass (u-v) ≤ R*δ^(d+1) ∧ ∀ a ∈ A, ∀ b ∈ B,
        envelope A B δ a b d ≤ mass (a ∘ u)+mass (b ∘ v) := by
  obtain ⟨C,p,w⟩ := buffer A B d
  let z := tags (level A B 0)
  have nz := mass_nn z
  refine ⟨4*C*2^(d+1)*(1+mass z),by positivity,fun δ hδ => ?_⟩
  have a := hδ.1
  obtain ⟨I,_,x,e⟩ := w (2*δ) (by positivity)
  let r := C*(2*δ)^(d+1)
  have rp : 0 ≤ r := by unfold r; positivity
  have k : 0 ≤ 2*r := by positivity
  refine ⟨_,inferInstance,tagged x z (2*r) true,tagged x z (2*r) false,
    by rw [tagged_mass _ _ k,tagged_mass _ _ k],tagged_feasible rp (by linarith [hδ.2])
    (fun a ha b hb => (e a ha b hb).2.2),?_,fun a ha b hb => ?_⟩
  · rw [tagged_diff _ _ k]
    unfold r
    rw [mul_pow]
    linarith only [show 0 ≤ C * 2^(d+1) * δ^(d+1) by positivity]
  · rw [tagged_img _ _ k,tagged_img _ _ k]
    refine ((env_mono A B hδ.1.le (by linarith : δ ≤ 2*δ) a b d).trans (e a ha b hb).1).trans ?_
    exact add_le_add (le_add_of_nonneg_right (mul_nonneg k (mass_nn _)))
      (le_add_of_nonneg_right (mul_nonneg k (mass_nn _)))

end Quantum.Height
