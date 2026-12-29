import Quantum.Adaptive.Height.HeightUpper

noncomputable section
open Finset Set
namespace Quantum.Height
variable {I J E F : Type} [Fintype I] [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

def tagged (x : I → E) (z : J → E) (r : ℝ) (l : Bool) : I ⊕ J ⊕ J → E :=
  Sum.elim x (Sum.elim (fun i => if l then (↑(Real.sqrt r):ℂ) • z i else 0)
    (fun i => if l then 0 else (↑(Real.sqrt r):ℂ) • z i))

lemma tagged_mass (x : I → E) (z : J → E) {r : ℝ} (p : 0 ≤ r) (l : Bool) :
    mass (tagged x z r l) = mass x + r * mass z := by
  cases l <;> simp [tagged,mass,Fintype.sum_sum_type,norm_smul,mul_pow,sq_abs,Real.sq_sqrt p,mul_sum]

lemma tagged_diff (x : I → E) (z : J → E) {r : ℝ} (p : 0 ≤ r) :
    mass (tagged x z r true-tagged x z r false) = 2*r*mass z := by
  simp [tagged,mass,Fintype.sum_sum_type,norm_smul,mul_pow,sq_abs,Real.sq_sqrt p,← mul_sum]
  ring

lemma tagged_img (x : I → E) (z : J → E) {r : ℝ} (p : 0 ≤ r) (l : Bool) (a : E →ₗ[ℂ] F) :
    mass (a ∘ tagged x z r l) = mass (a ∘ x) + r*mass (a ∘ z) := by
  cases l <;> simp [tagged,mass,Fintype.sum_sum_type,norm_smul,mul_pow,sq_abs,Real.sq_sqrt p,mul_sum]

lemma tagged_dif_img (x : I → E) (z : J → E) {r : ℝ} (p : 0 ≤ r) (a b : E →ₗ[ℂ] F) :
    mass (a ∘ tagged x z r true-b ∘ tagged x z r false) = diff x a b+r*signal z a b := by
  simp [tagged,mass,diff,signal,Fintype.sum_sum_type,norm_smul,mul_pow,sq_abs,Real.sq_sqrt p,← mul_sum]
  ring

lemma tagged_feasible {A B : Space E F} {x : I → E} {z : J → E} {δ r : ℝ}
    (p : 0 ≤ r) (q : δ ≤ 1/2)
    (h : ∀ a ∈ A, ∀ b ∈ B, δ*signal x a b ≤ diff x a b + r*signal z a b) :
    feasible A B δ (tagged x z (2*r) true) (tagged x z (2*r) false) := by
  intro a ha b hb
  have e := h a ha b hb
  have nn : 0 ≤ signal z a b := add_nonneg (mass_nn _) (mass_nn _)
  have rr : 0 ≤ 2*r := by positivity
  rw [tagged_img _ _ rr,tagged_img _ _ rr,tagged_dif_img _ _ rr]
  have m := mul_le_mul_of_nonneg_right q (mul_nonneg p nn)
  unfold signal at *
  linarith only [e,m]

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]

theorem height_upper {A B : Space E F} {d : ℕ} (h : level A B d ≠ ⊥) :
    ∃ M : ℝ, 0 < M ∧ ∀ δ ∈ Icc (0:ℝ) (1/2),
      ∃ (K : Type) (_ : Fintype K) (x y : K → E), 0 < mass x ∧ mass x = mass y ∧
      feasible A B δ x y ∧ mass (x-y) ≤ M*δ^(d+1)*mass x := by
  obtain ⟨C,p,e⟩ := chain_probe A B d
  let z := tags (level A B 0)
  let b := mass (tags (level A B d))
  have pb : 0 < b := tags_pos _ h
  have nz := mass_nn z
  let M := 4*C*(mass z+1)/b
  have mp : 0 < M := by unfold M; positivity
  refine ⟨M,mp,fun δ hδ => ?_⟩
  obtain ⟨q,u⟩ := hδ
  obtain ⟨K,f,x,l,m⟩ := e δ q
  let r := C*δ^(d+1)
  have rp : 0 ≤ r := by unfold r; positivity
  have r2 : 0 ≤ 2*r := by positivity
  have l₁ : b ≤ mass (tagged x z (2*r) true) := by
    rw [tagged_mass _ _ r2]
    exact l.trans (le_add_of_nonneg_right (mul_nonneg r2 nz))
  refine ⟨_,inferInstance,tagged x z (2*r) true,tagged x z (2*r) false,pb.trans_le l₁,
    by rw [tagged_mass _ _ r2,tagged_mass _ _ r2],
    tagged_feasible rp u (fun a ha b hb => (m a ha b hb).2),?_⟩
  rw [tagged_diff _ _ r2]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left l₁ (show 0 ≤ M*δ^(d+1) by positivity))
  have eq : M*b = 4*C*(mass z+1) := div_mul_cancel₀ _ pb.ne'
  rw [mul_right_comm M,eq]
  unfold r
  linarith only [mul_nonneg p.le (pow_nonneg q (d+1))]

end Quantum.Height
