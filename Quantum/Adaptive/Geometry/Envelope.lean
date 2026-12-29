import Quantum.Adaptive.Geometry.GainContinuity

noncomputable section
open Set
open Finset (sum_le_sum mul_sum)
namespace Quantum.Height
variable {E F K : Type} [Fintype K] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]

theorem eval_bound (H : Submodule ℂ E) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : E →ₗ[ℂ] F) (x : E), x ∈ H →
      ‖a x‖^2 ≤ C * mass (a ∘ tags H) * ‖x‖^2 := by
  let L := applied (F := F) (tags H)
  let B := stdOrthonormalBasis ℂ H
  let Z := fun i => (B i).val
  have kill (a : E →ₗ[ℂ] F) (k : L a = 0) : applied Z a = 0 := by
    ext i
    exact tags_zero H _ (fun j => congrArg (fun z => z.ofLp j) k) _ (B i).property
  obtain ⟨C,p,l⟩ := factor_estimate L (applied Z) kill
  refine ⟨C,p,fun a x hx => ?_⟩
  let X : H := ⟨x,hx⟩
  have e : a x = ∑ i, (B.repr X i) • a (Z i) := by
    have r := congrArg (fun u => a (H.subtype u)) (B.sum_repr X)
    simp only [map_sum,map_smul] at r
    exact r.symm
  have b : mass (a ∘ Z) ≤ C*mass (a ∘ tags H) := by
    rw [← vec_mass,← vec_mass]; exact l a
  rw [e]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_smul]
  refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖B.repr X i‖)
    (fun i => ‖a (Z i)‖)).trans ?_
  simp only [OrthonormalBasis.repr_apply_apply,B.sum_sq_norm_inner_right]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right b (sq_nonneg _)

theorem eval_mass (H : Submodule ℂ E) :
    ∃ C : ℝ, 0 < C ∧ ∀ (I : Type) [Fintype I] (a : E →ₗ[ℂ] F) (x : I → E),
      (∀ i, x i ∈ H) → mass (a ∘ x) ≤ C * mass (a ∘ tags H) * mass x := by
  obtain ⟨C,p,b⟩ := eval_bound (F := F) H
  refine ⟨C,p,?_⟩
  intro I _ a x hx
  unfold mass
  rw [mul_sum]
  exact sum_le_sum fun i _ => b _ _ (hx i)

variable (A B : Space E F)

def envelope (δ : ℝ) (a b : E →ₗ[ℂ] F) : ℕ → ℝ
  | 0 => signal (tags (level A B 0)) a b
  | j+1 => δ * envelope δ a b j + signal (tags (level A B (j+1))) a b

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
lemma signal_nn (x : K → E) (a b : E →ₗ[ℂ] F) : 0 ≤ signal x a b :=
  add_nonneg (mass_nn _) (mass_nn _)

omit [FiniteDimensional ℂ F] in
lemma env_nn {δ : ℝ} (p : 0 ≤ δ) (a b : E →ₗ[ℂ] F) (n : ℕ) :
    0 ≤ envelope A B δ a b n := by
  induction n with
  | zero => exact signal_nn _ _ _
  | succ n ih => exact add_nonneg (mul_nonneg p ih) (signal_nn _ _ _)

omit [FiniteDimensional ℂ F] in
lemma env_mono {δ ε : ℝ} (p : 0 ≤ δ) (q : δ ≤ ε) (a b : E →ₗ[ℂ] F) (n : ℕ) :
    envelope A B δ a b n ≤ envelope A B ε a b n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [envelope,envelope]
    exact add_le_add (mul_le_mul q ih (env_nn A B p a b _) (p.trans q)) le_rfl

set_option maxHeartbeats 500000 in
theorem buffer (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 ≤ δ → ∃ (I : Type) (_ : Fintype I) (x : I → E),
    ∀ a ∈ A, ∀ b ∈ B, envelope A B δ a b n ≤ signal x a b ∧
      diff (tags (level A B n)) a b ≤ diff x a b ∧
      δ*signal x a b ≤ diff x a b + C*δ^(n+1)*signal (tags (level A B 0)) a b := by
  induction n with
  | zero =>
    refine ⟨1,by norm_num,fun δ _ => ⟨_,inferInstance,tags (level A B 0),
      fun a _ b _ => ⟨le_rfl,le_rfl,?_⟩⟩⟩
    rw [pow_one,one_mul]
    exact le_add_of_nonneg_left (diff_nn _ _ _)
  | succ n ih =>
    obtain ⟨C,p,m⟩ := ih
    obtain ⟨G,q,g⟩ := tag_estimate A B n
    let R := G+1
    have r : 0 < R := by unfold R; positivity
    refine ⟨R*C*2^(n+1),by positivity,fun δ hδ => ?_⟩
    obtain ⟨I,_,x,e⟩ := m (2*δ) (by positivity)
    let y := tags (level A B (n+1))
    have z : 0 ≤ 2*R*δ := by positivity
    refine ⟨_,inferInstance,join (2*R*δ) x y,fun a ha b hb => ?_⟩
    obtain ⟨w,l,u⟩ := e a ha b hb
    have k : signal y a b ≤ R*diff x a b := (g a ha b hb).trans
      (mul_le_mul (by unfold R; linarith) l (diff_nn _ _ _) r.le)
    rw [diff_join z,signal_join z,envelope]
    refine ⟨add_le_add ?_ le_rfl,le_add_of_nonneg_left (mul_nonneg z (diff_nn _ _ _)),?_⟩
    · exact mul_le_mul (by unfold R; nlinarith) ((env_mono A B hδ (by linarith : δ ≤ 2*δ) a b n).trans w)
        (env_nn A B hδ a b n) z
    · rw [mul_pow] at u
      rw [pow_succ δ (n+1)]
      linarith only [mul_le_mul_of_nonneg_left u (mul_nonneg r.le hδ),
        mul_le_mul_of_nonneg_left k hδ,diff_nn y a b]

end Quantum.Height
