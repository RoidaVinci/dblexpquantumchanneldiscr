import Quantum.Examples.FlagDetector.Test

noncomputable section
open scoped InnerProductSpace
open Real
namespace Quantum.Qubit

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

structure Pair (s : ℝ) (x y : E) : Prop where
  left : ‖x‖ = 1
  right : ‖y‖ = 1
  cross : ⟪x,y⟫_ℂ = (s:ℂ)

theorem Pair.flip {s : ℝ} {x y : E} (p : Pair s x y) : Pair s y x := by
  refine ⟨p.right, p.left, ?_⟩
  rw [← inner_conj_symm, p.cross, Complex.conj_ofReal]

omit [InnerProductSpace ℂ E] in
lemma sq_unit {x : E} (h : ‖x‖^2 = 1) : ‖x‖ = 1 := by nlinarith [norm_nonneg x]

lemma unit_smul {x : E} (hx : ‖x‖ = 1) (t : ℝ) : ‖(t:ℂ) • x‖^2 = t^2 := by
  simp [norm_smul, hx, sq_abs]

lemma kill_error {s : ℝ} {x y : E} {f : E → ℝ} (p : Pair s x y) (hf : Effect f)
    (h : f x = 0) : f (x+y) ≤ 1 - s^2 := by
  have eq := hf.kill x h (1+s:ℂ) (y - (s:ℂ) • x)
  rw [show (1+s:ℂ) • x + (y - (s:ℂ) • x) = x+y by rw [add_smul,one_smul]; abel] at eq
  rw [eq]
  refine (hf.le _).trans ?_
  rw [@norm_sub_sq ℂ, p.right, unit_smul p.left, inner_smul_right, p.flip.cross]
  norm_num
  linarith

def injectSecond : E →ₗᵢ[ℂ] Double E where
  toFun x := both 0 x
  map_add' := by intros; apply WithLp.ofLp_injective 2; simp [both]
  map_smul' := by intros; apply WithLp.ofLp_injective 2; simp [both]
  norm_map' := by
    intro x
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp

abbrev Mem := Double (Double ℂ)

theorem frame {s : ℝ} (hs : s ∈ Set.Ico (0:ℝ) 1) :
    ∃ e f b : Mem, Pair s e f ∧ ‖b‖ = 1 ∧ ⟪b,f⟫_ℂ = 0 := by
  let e : Mem := both (both 1 0) 0
  let f : Mem := both (both (s:ℂ) (↑(√(1-s^2)):ℂ)) 0
  let b : Mem := both 0 (both 1 0)
  have a : 0 ≤ 1-s^2 := by nlinarith [hs.1,hs.2]
  refine ⟨e,f,b,⟨sq_unit ?_,sq_unit ?_,?_⟩,sq_unit ?_,?_⟩
  · simp [e]
  · simp [f,sq_abs,Real.sq_sqrt a]
  · simp [e,f,both]
  · simp [b]
  · simp [b,f,both]

end Quantum.Qubit
