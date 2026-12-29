import Quantum.Adaptive.Physical.PhysicalState

noncomputable section
open Finset Quantum.Sharing Quantum.Capacity
open scoped InnerProductSpace ComplexConjugate
namespace Quantum.Physical

variable {A B I J K R : Type} [Fintype A] [Fintype B] [Fintype K] [Fintype I]
  [Fintype J] [Fintype R] {m : ℕ}
  {G H : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Coordinates of the actual joint Kraus branch in a chosen local basis. -/
def amplitudes (W : A → Word B m → K → ℂ) (X : OrthonormalBasis A ℂ G)
    (Y : OrthonormalBasis B ℂ H) (S : OrthonormalBasis I ℂ H) (x : G) (k : K) :=
  applyM (tensor (Sharing.overlap S Y) m) (wave W (coords X x) k)

lemma amplitudes_dot {W : A → Word B m → K → ℂ} (tp : tracePreserving (kraus W))
    (X : OrthonormalBasis A ℂ G) (Y : OrthonormalBasis B ℂ H)
    (S : OrthonormalBasis I ℂ H) (T : OrthonormalBasis J ℂ H) (x y : G) :
    ∑ k, dot (tensor (Sharing.overlap S T) m) (amplitudes W X Y S x k)
      (amplitudes W X Y T y k) = ⟪x,y⟫_ℂ := by
  simp only [amplitudes,tensor_dot,wave_gram tp,coords,OrthonormalBasis.repr_apply_apply,
    inner_conj_symm,X.sum_inner_mul_inner]

lemma amplitudes_norm {W : A → Word B m → K → ℂ} (tp : tracePreserving (kraus W))
    (X : OrthonormalBasis A ℂ G) (Y : OrthonormalBasis B ℂ H)
    (S : OrthonormalBasis I ℂ H) (x : G) :
    ∑ k, flat (amplitudes W X Y S x k) = ‖x‖^2 := by
  have e := congrArg Complex.re (amplitudes_dot tp X Y S S x x)
  rw [show (⟪x,x⟫_ℂ).re = ‖x‖^2 from (norm_sq_eq_re_inner (𝕜 := ℂ) x).symm] at e
  simpa only [flat,energy,dot,tensor_id,Complex.re_sum,Complex.conj_mul',one_mul,
    ← Complex.ofReal_pow,Complex.ofReal_re] using e

lemma amplitudes_cost {W : A → Word B m → K → ℂ} {M : Individual.Channel R G H}
    {X : OrthonormalBasis A ℂ G} {Y : OrthonormalBasis B ℂ H}
    (h : AllMarginals (matrix M X Y) m (kraus W)) {f : H → ℝ} (S : Diagonal I f) (x : G) :
    ∑ k, energy (total S.cost 0 m) (amplitudes W X Y S.basis x k) = (m:ℝ) * M.apply f x := by
  have q := feed h (source (coords X x) (coords X x))
  have t := all_cost (post q (rotate_channel S.basis Y)) S.cost () ()
  rw [measured_cost,rotate_uses,source_apply,ensemble_rotate,ensemble_cost] at t
  exact t

/-- Equal physical marginals give the two measured continuation costs. No
symmetry of the joint channel or relation between the two bases is needed. -/
def ofJoint {W : A → Word B m → K → ℂ} {M : Individual.Channel R G H}
    {X : OrthonormalBasis A ℂ G} {Y : OrthonormalBasis B ℂ H}
    (tp : tracePreserving (kraus W)) (h : AllMarginals (matrix M X Y) m (kraus W))
    {f g : H → ℝ} (S : Diagonal I f) (T : Diagonal J g) :
    Extension K S T m (M.apply f) (M.apply g) where
  left := amplitudes W X Y S.basis
  right := amplitudes W X Y T.basis
  norm₀ := amplitudes_norm tp X Y S.basis
  norm₁ := amplitudes_norm tp X Y T.basis
  gram x y := by
    have e := congrArg Complex.re (amplitudes_dot tp X Y S.basis T.basis x y)
    simpa only [Complex.re_sum,dot,cross] using e
  marginal₀ := amplitudes_cost h S
  marginal₁ := amplitudes_cost h T

theorem extension_of_shareable {M : Individual.Channel R G H}
    {X : OrthonormalBasis A ℂ G} {Y : OrthonormalBasis B ℂ H}
    (h : Shareable m (matrix M X Y)) {f g : H → ℝ} (S : Diagonal I f) (T : Diagonal J g) :
    ∃ (K : Type) (_ : Fintype K), Nonempty (Extension K S T m (M.apply f) (M.apply g)) := by
  obtain ⟨L,⟨⟨K,_,W,rfl⟩,tp⟩,a⟩ := h
  exact ⟨K,inferInstance,⟨ofJoint tp a S T⟩⟩

end Quantum.Physical
