import Quantum.Geometry.Choi.ChoiTrace

noncomputable section
open Finset Set Quantum.Individual Quantum.Height Quantum.General Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace Quantum.Choi

variable {E F I J : Type} [Fintype I] [Fintype J]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

open InnerProductSpace in
lemma matrix_blocks (A : Channel I E F) (z : Joint E F) (i : Index E) :
    (matrix A z).ofLp i = ∑ j, channelAction A ((rankOne ℂ ((stdOrthonormalBasis ℂ E) i)
      ((stdOrthonormalBasis ℂ E) j)).toLinearMap) (z.ofLp j) := by
  simp only [matrix,gram_apply,WithLp.ofLp_sum,Finset.sum_apply,WithLp.ofLp_smul,
    Pi.smul_apply,PiLp.inner_apply,Finset.sum_smul,channelAction,LinearMap.sum_apply,
    LinearMap.comp_apply,ContinuousLinearMap.coe_coe,rankOne_apply,map_smul,
    LinearMap.adjoint_inner_right]
  rw [sum_comm]
  rfl

lemma born_matrix (A : Channel I E F) (x : E) (y : F) :
    born A x y = quad (matrix A) (probe x y) := by simp only [matrix,gram_quad,probe_dot,born]

theorem matrix_eq_iff (A : Channel I E F) (B : Channel J E F) :
    matrix A = matrix B ↔ channelAction A = channelAction B := by
  constructor
  · intro h
    apply action_eq_of_born
    intro x y
    rw [born_matrix,born_matrix,h]
  · intro h
    exact ContinuousLinearMap.ext fun z => PiLp.ext fun i => by rw [matrix_blocks,matrix_blocks,h]

/-- Translation space of the affine hull of trace-preserving Choi matrices. -/
def directions (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] :
    Submodule ℝ (Op E F) where
  carrier := {T | T.toLinearMap.IsSymmetric ∧ ∀ x, partialTrace T x = 0}
  zero_mem' := ⟨by intro x y; change ⟪(0:Joint E F),y⟫_ℂ = ⟪x,0⟫_ℂ; simp,
    by intro x; simp [partialTrace,quad]⟩
  add_mem' {S T} a b := ⟨a.1.add b.1,fun x => by rw [partial_add,a.2,b.2,add_zero]⟩
  smul_mem' r T h := ⟨symmetric_scale h.1 r,fun x => by rw [partial_scale,h.2,mul_zero]⟩

lemma finite_directions : FiniteDimensional ℝ (directions E F) := by
  let := FiniteDimensional.trans ℝ ℂ (Op E F)
  infer_instance

private def chartOf (M : Type) [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M] :
    M ≃ₗ[ℝ] (Fin (Module.finrank ℝ M) → ℝ) := (Module.finBasis ℝ M).equivFun

abbrev Param (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] :=
    Fin (Module.finrank ℝ (directions E F)) → ℝ

def chart : (directions E F) ≃ₗ[ℝ] Param E F := by
  let := finite_directions (E:=E) (F:=F)
  exact chartOf (directions E F)

def shift : Param E F →ₗ[ℝ] Op E F := (directions E F).subtype.comp chart.symm.toLinearMap

def point (u : Param E F) : Op E F := center E F + shift u

def domain (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] :
    Set (Param E F) := {u | PSD (point u)}

lemma point_injective : Function.Injective (point (E := E) (F := F)) := by
  intro u v e
  exact chart.symm.injective (Subtype.ext (add_left_cancel e))

theorem convex_domain : Convex ℝ (domain E F) := by
  intro u hu v hv a b ha hb ab z
  rw [point,map_add,map_smul,map_smul,quad_add,quad_add,quad_scale,quad_scale]
  have p := hu z
  have q := hv z
  rw [point,quad_add] at p q
  linarith only [mul_nonneg ha p,mul_nonneg hb q,
    congrArg (fun r : ℝ => r * quad (center E F) z) ab]

variable [Nontrivial F]

def coord (A : Channel I E F) : Param E F :=
  chart ⟨matrix A-center E F,(gram_symm _).sub center_symm,
    fun x => by rw [partial_sub,partial_matrix,center_trace,sub_self]⟩

lemma point_coord (A : Channel I E F) : point (coord A) = matrix A := by
  change center E F + (chart.symm (coord A)).val = matrix A
  rw [coord,LinearEquiv.symm_apply_apply]
  exact add_sub_cancel _ _

theorem coord_eq_iff (A : Channel I E F) (B : Channel J E F) :
    coord A = coord B ↔ channelAction A = channelAction B := by
  rw [← point_injective.eq_iff,point_coord,point_coord,matrix_eq_iff]

lemma coord_mem (A : Channel I E F) : coord A ∈ domain E F := by
  change PSD (point (coord A))
  rw [point_coord]
  exact matrix_psd A

theorem domain_exact {u : Param E F} :
    u ∈ domain E F ↔ ∃ A : Channel (Index (Joint E F)) E F, coord A = u := by
  constructor
  · intro h
    have s : (point u).toLinearMap.IsSymmetric := center_symm.add (chart.symm u).property.1
    have tp (x : E) : partialTrace (point u) x = ‖x‖^2 := by
      rw [point,partial_add,center_trace,show partialTrace (shift u) x = 0 from
        (chart.symm u).property.2 x,add_zero]
    obtain ⟨A,e⟩ := exists_channel (point u) s h tp
    exact ⟨A,point_injective ((point_coord A).trans e)⟩
  · rintro ⟨A,rfl⟩
    exact coord_mem A

private lemma small_linear {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] (T : X →ₗ[ℝ] Y)
    {r : ℝ} (hr : 0 < r) : ∀ᶠ u in 𝓝 0, ‖T u‖ < r := by
  have h0 : ‖T 0‖ < r := by rwa [map_zero,norm_zero]
  exact T.continuous_of_finiteDimensional.norm.continuousAt.eventually_lt continuousAt_const h0

omit [Nontrivial F] in
private lemma small_psd (u : Param E F) (hb : ‖shift u‖ < (Module.finrank ℂ F : ℝ)⁻¹) :
    u ∈ domain E F := by
  intro z
  have hq : |quad (shift u) z| ≤ ‖z‖ * (‖shift u‖ * ‖z‖) :=
    (Complex.abs_re_le_norm ⟪z,shift u z⟫_ℂ).trans ((norm_inner_le_norm z _).trans
      (mul_le_mul_of_nonneg_left ((shift u).le_opNorm z) (norm_nonneg _)))
  rw [point,quad_add,center_quad]
  linarith only [neg_le_abs (quad (shift u) z),hq,mul_le_mul_of_nonneg_right hb.le (sq_nonneg ‖z‖)]

set_option maxHeartbeats 600000 in
theorem center_interior : (0 : Param E F) ∈ interior (domain E F) := by
  have h : 0 < Module.finrank ℂ F := Module.finrank_pos
  have ev := small_linear (X:=Param E F) (Y:=Op E F) shift
    (show 0 < (Module.finrank ℂ F : ℝ)⁻¹ by positivity)
  exact mem_interior_iff_mem_nhds.mpr (ev.mono small_psd)

theorem singular_frontier {u : Param E F} (p : u ∈ domain E F) {z : Joint E F} (nz : z ≠ 0)
    (hz : quad (point u) z = 0) : u ∈ frontier (domain E F) := by
  refine ⟨subset_closure p,?_⟩
  intro hi
  have co : Continuous (fun t : ℝ => t • u) := continuous_id.smul continuous_const
  have l : Tendsto (fun t : ℝ => t • u) (𝓝[>] (1:ℝ)) (𝓝 u) := by
    simpa only [one_smul] using (co.continuousAt (x:=1)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (1:ℝ)))
  have ev : ∀ᶠ t : ℝ in 𝓝[>] (1:ℝ), t • u ∈ domain E F := l (mem_interior_iff_mem_nhds.mp hi)
  have gt : ∀ᶠ t : ℝ in 𝓝[>] (1:ℝ), 1 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,k⟩ := (gt.and ev).exists
  have q := k z
  rw [point,map_smul,quad_add,quad_scale] at q
  rw [point,quad_add] at hz
  linarith only [q,mul_pos (sub_pos.mpr ht) (center_strict nz),congrArg (fun r => t*r) hz]

theorem not_full_frontier {A : Channel I E F} (e : ¬ Full A) :
    coord A ∈ frontier (domain E F) := by
  have ke : LinearMap.ker (matrix A).toLinearMap ≠ ⊥ := fun k => e (LinearMap.range_eq_top.mpr
    (LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp k)))
  obtain ⟨z,hz,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ke
  exact singular_frontier (coord_mem A) nz (by
    rw [point_coord,quad,show matrix A z = 0 from hz,inner_zero_right,Complex.zero_re])

end Quantum.Choi
