import Quantum.Adaptive.Physical.PhysicalTensor
import Quantum.Memory.Individual.IndividualEffect

noncomputable section
open Finset Quantum.Sharing Quantum.Capacity
open scoped InnerProductSpace ComplexConjugate
namespace Quantum.Physical

variable {A B K I : Type} [Fintype A] [Fintype B] [Fintype K] [Fintype I]
  {G H : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def source (x y : A → ℂ) : Kernel Unit A := fun _ _ i j => x i * conj (y j)

def ensemble (x y : K → B → ℂ) : Kernel Unit B :=
  fun _ _ i j => ∑ k, x k i * conj (y k j)

def wave (W : A → B → K → ℂ) (x : A → ℂ) (k : K) (b : B) := ∑ i, x i * W i b k

omit [Fintype B] in
lemma source_apply (W : A → B → K → ℂ) (x y : A → ℂ) :
    compose (source x y) (kraus W) = ensemble (wave W x) (wave W y) := by
  funext i j b c
  simp only [compose,source,kraus,ensemble,wave,map_sum,map_mul,Capacity.expand]
  simp only [mul_sum]
  rw [← move_sum]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

omit [Fintype I] in
lemma ensemble_rotate (x y : K → B → ℂ) (U : I → B → ℂ) :
    compose (ensemble x y) (rotate U) =
      ensemble (fun k => applyM U (x k)) (fun k => applyM U (y k)) := by
  funext i j b c
  simp only [compose,rotate,ensemble,applyM,map_sum,map_mul,Capacity.expand]
  simp only [sum_mul]
  rw [← move_sum]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

lemma ensemble_cost (x : K → B → ℂ) (a : B → ℝ) :
    cost a (ensemble x x) () () = ∑ k, energy a (x k) := by
  simp only [ensemble,cost,energy,Complex.re_sum,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    Complex.ofReal_re,mul_sum]
  exact sum_comm

lemma wave_gram {W : A → B → K → ℂ} (h : tracePreserving (kraus W)) (x y : A → ℂ) :
    ∑ k, ∑ b, conj (wave W x k b) * wave W y k b = ∑ i, conj (x i) * y i := by
  classical
  have e : ∑ b, compose (source y x) (kraus W) () () b b = ∑ i, y i * conj (x i) := by
    unfold compose
    rw [move_sum]
    simp [← mul_sum,h _ _,source,mul_ite]
  rw [source_apply] at e
  unfold ensemble at e
  rw [sum_comm] at e
  simpa only [mul_comm] using e

def entries (M : Individual.Channel K G H) (X : OrthonormalBasis A ℂ G)
    (Y : OrthonormalBasis B ℂ H) (i : A) (b : B) (k : K) := coords Y (M.A k (X i)) b

def matrix (M : Individual.Channel K G H) (X : OrthonormalBasis A ℂ G)
    (Y : OrthonormalBasis B ℂ H) : Kernel A B := kraus (entries M X Y)

lemma entries_wave (M : Individual.Channel K G H) (X : OrthonormalBasis A ℂ G)
    (Y : OrthonormalBasis B ℂ H) (x : G) :
    wave (entries M X Y) (coords X x) = (fun k => coords Y (M.A k x)) := by
  funext k b
  have q : M.A k x = ∑ i, X.repr x i • M.A k (X i) := by
    simpa only [map_sum,map_smul] using congrArg (M.A k) (X.sum_repr x).symm
  conv => rhs; rw [q]
  simp only [wave,entries,coords,OrthonormalBasis.repr_apply_apply,inner_sum,inner_smul_right]

lemma measured_cost (M : Individual.Channel K G H) (X : OrthonormalBasis A ℂ G)
    (Y : OrthonormalBasis B ℂ H) (x : G) {f : H → ℝ} (D : Diagonal I f) :
    cost D.cost (compose (compose (source (coords X x) (coords X x)) (matrix M X Y))
      (rotate (Sharing.overlap D.basis Y))) () () = M.apply f x := by
  rw [matrix,source_apply,entries_wave,ensemble_rotate]
  simp only [spectral,ensemble_cost,D.coords_cost,Individual.Channel.apply]

end Quantum.Physical
