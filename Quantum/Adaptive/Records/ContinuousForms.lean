import Quantum.Adaptive.Records.ContinuousIntegral
import Quantum.Memory.Sharing.SharingForms

noncomputable section
open Finset Set MeasureTheory Filter Quantum.Sharing
open scoped InnerProductSpace
namespace Quantum.Quadrature

variable {Ω G I J : Type} [Fintype I] [Fintype J] [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]

lemma coordinate_integrable {f : Ω → I → ℝ} (h : ∀ i, Integrable (fun x => f x i) μ) :
    Integrable f μ := by
  classical
  have e : f = fun x => ∑ i, f x i • (Pi.single i 1 : I → ℝ) := by
    funext x i
    simp [Finset.sum_apply,Pi.single_apply]
  rw [e]
  exact integrable_finsetSum univ (fun i _ => (h i).smul_const _)

def polar (p : G → ℝ) (x y : G) := (p (x+y) - p x - p y)/2

omit [InnerProductSpace ℂ G] in
lemma polar_integrable {p : Ω → G → ℝ} (h : ∀ x, Integrable (fun ω => p ω x) μ) (x y : G) :
    Integrable (fun ω => polar (p ω) x y) μ := ((h (x+y) |>.sub (h x)).sub (h y)).div_const _

lemma polar_norm {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : G →ₗ[ℂ] H) (x y : G) :
    polar (fun z => ‖T z‖^2) x y = (⟪T x,T y⟫_ℂ).re := by
  dsimp [polar]
  rw [map_add,@norm_add_sq ℂ]
  change (_ + 2*(⟪T x,T y⟫_ℂ).re + _ - _ - _)/2 = _
  ring

lemma form_coords (B : Module.Basis I ℝ G) {p : G → ℝ} (hp : Form p) (x : G) :
    p x = ∑ i, ∑ j, (B.repr x i * B.repr x j) * polar p (B i) (B j) := by
  obtain ⟨H,_,_,_,T,hT⟩ := hp
  have e : T x = ∑ i, (↑(B.repr x i) : ℂ) • T (B i) := by
    have h := congrArg (T.restrictScalars ℝ) (B.sum_repr x).symm
    simpa only [map_sum,map_smul,LinearMap.restrictScalars_apply,Complex.coe_smul] using h
  have h : p = fun y => ‖T y‖^2 := funext hT
  rw [hT,show ‖T x‖^2 = (⟪T x,T x⟫_ℂ).re from norm_sq_eq_re_inner (𝕜 := ℂ) _,e,h]
  simp only [sum_inner,inner_sum,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
    Complex.re_sum,Complex.re_ofReal_mul,polar_norm,mul_assoc,mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [← inner_conj_symm (T (B j)) (T (B i)),Complex.conj_re]

def coords (B : Module.Basis I ℝ G) (p : J → G → ℝ) (t : J × I × I) :=
  polar (p t.1) (B t.2.1) (B t.2.2)

def recover (B : Module.Basis I ℝ G) (j : J) (x : G) : (J × I × I → ℝ) →ₗ[ℝ] ℝ where
  toFun v := ∑ i, ∑ k, (B.repr x i * B.repr x k) * v (j,i,k)
  map_add' := by intros; simp [mul_add,sum_add_distrib]
  map_smul' := by intros; simp [mul_sum,mul_left_comm]

omit [Fintype J] in
lemma form_recover (B : Module.Basis I ℝ G) {p : J → G → ℝ} (j : J) (h : Form (p j)) (x : G) :
    recover B j x (coords B p) = p j x := (form_coords B h x).symm

/-- One positive quadrature simultaneously preserves every input value of
each member of a finite family of integrable quantum effects. -/
theorem form_samples [FiniteDimensional ℂ G] {p : Ω → J → G → ℝ} {S : Set Ω}
    (hf : ∀ ω ∈ S, ∀ j, Form (p ω j)) (hi : ∀ j x, Integrable (fun ω => p ω j x) μ)
    (hS : ∀ᵐ ω ∂μ, ω ∈ S) :
    ∃ (K : Type) (_ : Fintype K) (w : K → ℝ) (z : K → Ω),
      (∀ k, 0 ≤ w k) ∧ (∀ k, z k ∈ S) ∧
      ∀ j x, ∑ k, w k * p (z k) j x = ∫ ω, p ω j x ∂μ := by
  let : FiniteDimensional ℝ G := FiniteDimensional.trans ℝ ℂ G
  let B := Module.finBasis ℝ G
  let F := fun ω => coords B (p ω)
  have f : Integrable F μ := coordinate_integrable (fun t =>
    polar_integrable (p := fun ω => p ω t.1) (hi t.1) (B t.2.1) (B t.2.2))
  obtain ⟨K,_,w,z,nn,s,e⟩ := integral_mem f hS
  refine ⟨K,inferInstance,w,z,nn,s,fun j x => ?_⟩
  let L := LinearMap.toContinuousLinearMap (recover B j x)
  have q (ω) (a : ω ∈ S) : L (F ω) = p ω j x := form_recover B j (hf ω a j) x
  have v := congrArg L e
  rw [map_sum,← L.integral_comp_comm f] at v
  refine Eq.trans ?_ (v.trans (integral_congr_ae (hS.mono q)))
  exact sum_congr rfl fun k _ => by rw [map_smul,q _ (s k),smul_eq_mul]

end Quantum.Quadrature
