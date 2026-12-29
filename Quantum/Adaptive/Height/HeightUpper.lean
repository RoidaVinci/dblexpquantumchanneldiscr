import Quantum.Adaptive.Height.HeightLower

noncomputable section
open Finset Set
namespace Quantum.Height
variable {I J E F : Type} [Fintype I] [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

def signal (x : I → E) (a b : E →ₗ[ℂ] F) := mass (a ∘ x) + mass (b ∘ x)
def diff (x : I → E) (a b : E →ₗ[ℂ] F) := mass (a ∘ x - b ∘ x)
def join (r : ℝ) (x : I → E) (y : J → E) : I ⊕ J → E :=
  Sum.elim (fun i => (↑(Real.sqrt r):ℂ) • x i) y

lemma mass_join {r : ℝ} (pr : 0 ≤ r) (x : I → E) (y : J → E) :
    mass (join r x y) = r*mass x+mass y := by
  simp [mass,join,Fintype.sum_sum_type,norm_smul,mul_pow,Real.sq_sqrt pr,mul_sum,sq_abs]

lemma signal_join {r : ℝ} (pr : 0 ≤ r) (x : I → E) (y : J → E) (a b : E →ₗ[ℂ] F) :
    signal (join r x y) a b = r*signal x a b + signal y a b := by
  simp [signal,mass,join,Fintype.sum_sum_type,norm_smul,mul_pow,Real.sq_sqrt pr,← mul_sum,sq_abs]
  ring

lemma diff_join {r : ℝ} (pr : 0 ≤ r) (x : I → E) (y : J → E) (a b : E →ₗ[ℂ] F) :
    diff (join r x y) a b = r*diff x a b + diff y a b := by
  simp [diff,mass,join,Fintype.sum_sum_type,← smul_sub,norm_smul,mul_pow,Real.sq_sqrt pr,mul_sum,sq_abs]

omit [InnerProductSpace ℂ E] in
lemma mass_nn (x : I → E) : 0 ≤ mass x := sum_nonneg fun _ _ => sq_nonneg _
lemma diff_nn (x : I → E) (a b : E →ₗ[ℂ] F) : 0 ≤ diff x a b := mass_nn _

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]

def tags (H : Submodule ℂ E) (i : Fin (Module.finrank ℂ H)) : E := Module.finBasis ℂ H i

omit [FiniteDimensional ℂ F] in
lemma tags_zero (H : Submodule ℂ E) (a : E →ₗ[ℂ] F) (e : ∀ i, a (tags H i) = 0) :
    ∀ x ∈ H, a x = 0 := by
  have z : a.comp H.subtype = 0 := (Module.finBasis ℂ H).ext e
  exact fun x h => LinearMap.congr_fun z ⟨x,h⟩

lemma tags_pos (H : Submodule ℂ E) (h : H ≠ ⊥) : 0 < mass (tags H) := by
  by_contra! e
  have z := (sum_eq_zero_iff_of_nonneg (s := univ)
    (f := fun i => ‖tags H i‖^2) (fun _ _ => sq_nonneg _)).mp (le_antisymm e (mass_nn _))
  have u := tags_zero H (LinearMap.id (R := ℂ) (M := E)) (fun i => by simpa using z i (mem_univ i))
  exact h (eq_bot_iff.mpr (fun x hx => u x hx))

def imageMap (x : I → E) (A B : Space E F) (c : A × B →ₗ[ℂ] (E →ₗ[ℂ] F)) :
    A × B →ₗ[ℂ] PiLp 2 (fun _ : I => F) where
  toFun z := WithLp.toLp 2 (fun i => c z (x i))
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
lemma image_sq (x : I → E) (A B : Space E F) (c : A × B →ₗ[ℂ] (E →ₗ[ℂ] F)) (z : A × B) :
    ‖imageMap x A B c z‖^2 = mass ((c z) ∘ x) := PiLp.norm_sq_eq_of_L2 _ _

theorem tag_estimate (A B : Space E F) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ a ∈ A, ∀ b ∈ B, signal (tags (level A B (n+1))) a b ≤
      C*diff (tags (level A B n)) a b := by
  let H := level A B n
  let L := level A B (n+1)
  let f := A.subtype.comp (LinearMap.fst ℂ (↥A) (↥B))
  let g := B.subtype.comp (LinearMap.snd ℂ (↥A) (↥B))
  let D := imageMap (tags H) A B (f-g)
  let P := imageMap (tags L) A B f
  let Q := imageMap (tags L) A B g
  have e (z : A × B) (hz : D z = 0) : P z = 0 ∧ Q z = 0 := by
    have h := tags_zero H ((f-g) z) (fun i => congrArg (fun u => u.ofLp i) hz)
    have k : ∀ x ∈ H, z.1.val x = z.2.val x := fun x hx => sub_eq_zero.mp (h x hx)
    let p : matching A B H := ⟨(z.1.val,z.2.val),z.1.property,z.2.property,k⟩
    have l (i) : z.1.val (tags L i) = 0 := (Module.finBasis ℂ L i).property.2 p
    constructor
    · ext i; exact l i
    · ext i; exact (k _ (Module.finBasis ℂ L i).property.1).symm.trans (l i)
  obtain ⟨C,p,c⟩ := factor_estimate D P (fun z hz => (e z hz).1)
  obtain ⟨G,q,d⟩ := factor_estimate D Q (fun z hz => (e z hz).2)
  refine ⟨C+G,by positivity,fun a ha b hb => ?_⟩
  let z : A × B := (⟨a,ha⟩,⟨b,hb⟩)
  have m := add_le_add (c z) (d z)
  unfold P Q D at m
  rw [image_sq,image_sq,image_sq,← add_mul] at m
  exact m

theorem chain_probe (A B : Space E F) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 ≤ δ → ∃ (K : Type) (_ : Fintype K) (x : K → E),
      mass (tags (level A B n)) ≤ mass x ∧ ∀ a ∈ A, ∀ b ∈ B,
      diff (tags (level A B n)) a b ≤ diff x a b ∧
      δ*signal x a b ≤ diff x a b + C*δ^(n+1)*signal (tags (level A B 0)) a b := by
  induction n with
  | zero =>
    refine ⟨1,by norm_num,fun δ _ => ⟨_,inferInstance,tags (level A B 0),le_rfl,
      fun a _ b _ => ⟨le_rfl,?_⟩⟩⟩
    rw [pow_one,one_mul]
    exact le_add_of_nonneg_left (diff_nn _ _ _)
  | succ n ih =>
    obtain ⟨C,p,m⟩ := ih
    obtain ⟨G,q,g⟩ := tag_estimate A B n
    refine ⟨G*C*2^(n+1),by positivity,fun δ hδ => ?_⟩
    obtain ⟨K,ft,x,hx,e⟩ := m (2*δ) (by positivity)
    let y := tags (level A B (n+1))
    have r : 0 ≤ 2*G*δ := by positivity
    refine ⟨_,inferInstance,join (2*G*δ) x y,?_,fun a ha b hb => ?_⟩
    · rw [mass_join r]; exact le_add_of_nonneg_left (mul_nonneg r (mass_nn _))
    obtain ⟨l,u⟩ := e a ha b hb
    have k : signal y a b ≤ G*diff x a b := (g a ha b hb).trans (mul_le_mul_of_nonneg_left l q.le)
    rw [diff_join r,signal_join r]
    refine ⟨le_add_of_nonneg_left (mul_nonneg r (diff_nn _ _ _)),?_⟩
    rw [mul_pow] at u
    rw [pow_succ δ (n+1)]
    linarith only [mul_le_mul_of_nonneg_left u (mul_nonneg q.le hδ),
      mul_le_mul_of_nonneg_left k hδ,diff_nn y a b]

end Quantum.Height
