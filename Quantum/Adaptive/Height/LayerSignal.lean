import Quantum.Adaptive.Geometry.Envelope
import Quantum.Adaptive.Height.Layers

noncomputable section
open Set
open Finset (sum_le_sum sum_add_distrib mul_sum)
namespace Quantum.Height
variable {E F K : Type} [Fintype K] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

omit [InnerProductSpace ℂ E] in
lemma mass_sub_est (x y : K → E) : mass (x-y) ≤ 2*mass x+2*mass y := by
  unfold mass
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  simp only [Pi.sub_apply]
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (x i) (y i)) 2
  linarith only [h,sq_nonneg (‖x i‖-‖y i‖)]

lemma mass_split (a : E →ₗ[ℂ] F) (x y : K → E) :
    mass (a ∘ x) ≤ 2*mass (a ∘ (x-y)) + 2*mass (a ∘ y) := by
  unfold mass
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun i _ => by simpa using Qubit.norm_pair (a (x i)) (a (y i))

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] (A B : Space E F)

def rest (x : K → E) (j : ℕ) := tail (level A B j) ∘ x

omit [FiniteDimensional ℂ F] [Fintype K] in
lemma rest_layer (x : K → E) (j : ℕ) (i : K) :
    (rest A B x (j+1) - rest A B x j) i ∈ level A B j := by
  have u := tail_mem (level A B j) (x i)
  have v := descending A B (Nat.le_succ j) (tail_mem (level A B (j+1)) (x i))
  simpa [rest] using (level A B j).sub_mem u v

set_option maxHeartbeats 600000 in
theorem partial_signal (j : ℕ) :
    ∃ R : ℝ, 0 < R ∧ ∀ (I : Type) [Fintype I] (x : I → E) (a b c : E →ₗ[ℂ] F)
      (M δ : ℝ), 0 < M → δ ∈ Ioc (0:ℝ) 1 →
      (∀ l ≤ j+1, mass (rest A B x l) ≤ M * δ^(j+1-l)) →
      (∀ l, mass (c ∘ tags (level A B l)) ≤ signal (tags (level A B l)) a b) →
      mass (c ∘ rest A B x (j+1)) ≤ R*M*envelope A B δ a b j := by
  induction j with
  | zero =>
    obtain ⟨C,p,e⟩ := eval_mass (F := F) (level A B 0)
    refine ⟨C,p,?_⟩
    intro I _ x a b c M δ h _ l r
    have u := e I c (rest A B x 1) (fun _ => Submodule.mem_top)
    have v : mass (rest A B x 1) ≤ M := by simpa using l 1 le_rfl
    refine u.trans ?_
    rw [envelope,mul_right_comm C M]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (r 0) p.le) v (mass_nn _) (mul_nonneg p.le (signal_nn _ _ _))
  | succ j ih =>
    obtain ⟨R,r,w⟩ := ih
    obtain ⟨C,p,e⟩ := eval_mass (F := F) (level A B (j+1))
    refine ⟨2*R+8*C,by positivity,?_⟩
    intro I _ x a b c M δ h hδ l u
    have d := hδ.1
    have z := w I x a b c (M*δ) δ (by positivity) hδ (fun i hi => by
      have a := l i (by omega)
      rwa [show j+1+1-i = (j+1-i)+1 by omega,pow_succ',← mul_assoc] at a) u
    have f := e I c _ (rest_layer A B x (j+1))
    have p₁ : mass (rest A B x (j+1+1)) ≤ M := by simpa using l (j+1+1) le_rfl
    have p₂ : mass (rest A B x (j+1)) ≤ M := by
      have y := l (j+1) (by omega)
      rw [show j+1+1-(j+1) = 1 by omega,pow_one] at y
      exact y.trans (mul_le_of_le_one_right h.le hδ.2)
    have p₃ : mass (rest A B x (j+1+1) - rest A B x (j+1)) ≤ 4*M :=
      (mass_sub_est _ _).trans (by linarith only [p₁,p₂])
    have a' := f.trans (mul_le_mul (mul_le_mul_of_nonneg_left (u (j+1)) p.le) p₃
      (mass_nn _) (mul_nonneg p.le (signal_nn _ _ _)))
    rw [envelope]
    linarith only [mass_split c (rest A B x (j+1+1)) (rest A B x (j+1)),z,a',
      mul_nonneg (mul_nonneg r.le h.le) (signal_nn (tags (level A B (j+1))) a b),
      mul_nonneg (mul_nonneg (mul_nonneg p.le h.le) d.le) (env_nn A B d.le a b j)]

omit [FiniteDimensional ℂ F] in
lemma env_first {δ : ℝ} (p : 0 ≤ δ) (a b : E →ₗ[ℂ] F) (d : ℕ) :
    δ^d*signal (tags (level A B 0)) a b ≤ envelope A B δ a b d := by
  induction d with
  | zero => simp [envelope]
  | succ d ih =>
    rw [pow_succ',mul_assoc,envelope]
    exact (mul_le_mul_of_nonneg_left ih p).trans (le_add_of_nonneg_right (signal_nn _ _ _))

theorem full_signal {d : ℕ} (h : level A B (d+1) = ⊥) {M : ℝ} (p : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (I : Type) [Fintype I] (x y : I → E) (δ : ℝ),
      δ ∈ Ioc (0:ℝ) 1 → feasible A B δ x y → mass (x-y) ≤ M*δ^(d+1) →
      ∀ a b : E →ₗ[ℂ] F, mass (a ∘ x) + mass (b ∘ y) ≤ C * envelope A B δ a b d := by
  obtain ⟨R,r,w⟩ := partial_signal A B d
  obtain ⟨T,t,v⟩ := tails A B d M p
  obtain ⟨P,q,e⟩ := eval_mass (F := F) (level A B 0)
  refine ⟨3*R*T+2*P*M,by positivity,?_⟩
  intro I _ x y δ hδ f l a b
  have j := v I x y δ hδ f l
  have z : rest A B x (d+1) = x := by
    funext i
    have u := tail_mem (level A B (d+1)) (x i)
    rw [h,Submodule.mem_bot,sub_eq_zero] at u
    unfold rest
    rw [Function.comp_apply,h];exact u.symm
  have a' := w I x a b a T δ t hδ j (fun _ => le_add_of_nonneg_right (mass_nn _))
  have b' := w I x a b b T δ t hδ j (fun _ => le_add_of_nonneg_left (mass_nn _))
  rw [z] at a' b'
  have l' : mass (y-x) ≤ M*δ^(d+1) := by
    rw [← vec_mass,show vec (y-x) = -(vec (x-y)) from by
      change vec y - vec x = -(vec x - vec y);rw [neg_sub],norm_neg,vec_mass]
    exact l
  have l₀ : mass (b ∘ (y-x)) ≤ P*M*envelope A B δ a b d := by
    have u := e I b (y-x) (fun _ => Submodule.mem_top)
    have g : δ^(d+1) * mass (b ∘ tags (level A B 0)) ≤ envelope A B δ a b d := by
      refine le_trans ?_ (env_first A B hδ.1.le a b d)
      exact mul_le_mul (pow_le_pow_of_le_one hδ.1.le hδ.2 (Nat.le_succ d))
        (le_add_of_nonneg_left (mass_nn _)) (mass_nn _) (pow_nonneg hδ.1.le _)
    refine u.trans ((mul_le_mul_of_nonneg_left l' (mul_nonneg q.le (mass_nn _))).trans ?_)
    linarith only [mul_le_mul_of_nonneg_left g (mul_nonneg q.le p.le)]
  linarith only [a',b',mass_split b y x,l₀]

end Quantum.Height
