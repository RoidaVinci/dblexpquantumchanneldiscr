import Quantum.Memory.Individual.IndividualTree
import Quantum.Foundations.Conversion
import Quantum.Examples.FlagDetector.Protocol

noncomputable section
open Real Set
open scoped InnerProductSpace
namespace Quantum.Individual.Batch

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] {s : ℝ}

/-- An isometric preparation on the two canonical input rays. -/
lemma prepare {x y : E} (xy : Qubit.Pair s x y) (hs : s ∈ Ico (0:ℝ) 1) :
    ∃ T : Q →ₗᵢ[ℂ] E, T base = x ∧ T (near s) = y := by
  let r := √(1-s^2)
  have q : 0 < 1-s^2 := by nlinarith [hs.1,hs.2]
  have p : 0 < r := Real.sqrt_pos.mpr q
  have nz : (r:ℂ) ≠ 0 := by exact_mod_cast p.ne'
  have rr : r^2 = 1-s^2 := Real.sq_sqrt q.le
  let z := y - (s:ℂ) • x
  have e : ‖z‖ = r := by
    apply (sq_eq_sq₀ (norm_nonneg _) p.le).mp
    rw [show z = y - (s:ℂ) • x from rfl,@norm_sub_sq ℂ,xy.right,
      Qubit.unit_smul xy.left,inner_smul_right,xy.flip.cross,rr]
    norm_num
    ring
  let w := (r:ℂ)⁻¹ • z
  have wn : ‖w‖ = 1 := by simp [w,norm_smul,e,abs_of_pos p,p.ne']
  have dot : ⟪x,w⟫_ℂ = 0 := by
    unfold w z
    rw [inner_smul_right,inner_sub_right,inner_smul_right,xy.cross,inner_self_eq_norm_sq_to_K,xy.left]
    simp
  let T : Q →ₗᵢ[ℂ] E :=
    { toFun := fun v => v.fst • x + v.snd • w
      map_add' := by intros; simp [add_smul]; abel
      map_smul' := by intros; simp [smul_add,mul_smul]
      norm_map' := by
        intro v
        apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        rw [WithLp.prod_norm_sq_eq_of_L2 v]
        simp [@norm_add_sq ℂ,norm_smul,xy.left,wn,inner_smul_left,inner_smul_right,dot] }
  refine ⟨T,by simp [T,base,both],?_⟩
  change (s:ℂ) • x + (r:ℂ) • ((r:ℂ)⁻¹ • z) = y
  rw [smul_inv_smul₀ nz]
  unfold z
  abel

structure Decoder (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  d : ℕ
  channel : Channel (Fin d) E Q

def Decoder.rays (R : Decoder E) (U V : Submodule ℂ E) (s : ℝ) : Prop :=
  (∀ x ∈ U, ∀ i, ∃ c : ℂ, R.channel.A i x = c • base) ∧
  (∀ y ∈ V, ∀ i, ∃ c : ℂ, R.channel.A i y = c • near s)

variable [FiniteDimensional ℂ F]

def split (T : E →ₗᵢ[ℂ] Double F) (i : Fin (Module.finrank ℂ F)) : E →ₗ[ℂ] Q where
  toFun x := both (((stdOrthonormalBasis ℂ F).repr (T x).fst).ofLp i)
    (((stdOrthonormalBasis ℂ F).repr (T x).snd).ofLp i)
  map_add' := by intro x y; apply extQ <;> simp [both]
  map_smul' := by intro c x; apply extQ <;> simp [both]

/-- Partial trace of the ancillary output of a common isometry. -/
def discard (T : E →ₗᵢ[ℂ] Double F) : Decoder E where
  d := Module.finrank ℂ F
  channel := {
    A := split T
    total := by
      intro x
      simp only [split,LinearMap.coe_mk,AddHom.coe_mk,both_norm,Finset.sum_add_distrib]
      rw [← PiLp.norm_sq_eq_of_L2,← PiLp.norm_sq_eq_of_L2,LinearIsometryEquiv.norm_map,
        LinearIsometryEquiv.norm_map,← WithLp.prod_norm_sq_eq_of_L2,T.norm_map] }

lemma discard_left (T : E →ₗᵢ[ℂ] Double F) {x : E} {u : F} (h : T x = injectFirst u)
    (i : Fin (discard T).d) : ∃ c : ℂ, (discard T).channel.A i x = c • base := by
  refine ⟨((stdOrthonormalBasis ℂ F).repr u).ofLp i,?_⟩
  change split T i x = _
  apply extQ <;> simp [split,h,injectFirst,both,base]
  rfl

lemma discard_right (T : E →ₗᵢ[ℂ] Double F) {x : E} {u : F} {hs : s ∈ Icc (0:ℝ) 1}
    (h : T x = Conversion.ray s hs u) (i : Fin (discard T).d) :
    ∃ c : ℂ, (discard T).channel.A i x = c • near s := by
  refine ⟨((stdOrthonormalBasis ℂ F).repr u).ofLp i,?_⟩
  change split T i x = _
  have eq (c : ℂ) : ((stdOrthonormalBasis ℂ F).repr (c • u)).ofLp i =
      ((stdOrthonormalBasis ℂ F).repr u).ofLp i * c := by rw [map_smul,mul_comm]; rfl
  apply extQ
  · change ((stdOrthonormalBasis ℂ F).repr (T x).fst).ofLp i = _
    rw [h]
    exact eq (s:ℂ)
  · change ((stdOrthonormalBasis ℂ F).repr (T x).snd).ofLp i = _
    rw [h]
    exact eq (↑(√(1-s^2)):ℂ)

omit [FiniteDimensional ℂ F] in
lemma decode [FiniteDimensional ℂ E] {U V : Submodule ℂ E} {hs : s ∈ Icc (0:ℝ) 1}
    (h : Conversion.Converts U V s hs) : ∃ R : Decoder E, R.rays U V s := by
  obtain ⟨m,A,B,T,f,g⟩ := h
  exact ⟨discard T,fun x hx => discard_left T (f ⟨x,hx⟩),
    fun y hy => discard_right T (g ⟨y,hy⟩)⟩

end Quantum.Individual.Batch
