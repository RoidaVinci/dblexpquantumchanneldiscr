import Quantum.Memory.Examples.MemoryExamplesSymmetric
import Quantum.Memory.Sharing.SharingExtension
import Quantum.Memory.Individual.IndividualEffect

noncomputable section
open Finset Set Quantum.Sharing Quantum.Qubit Quantum.Individual.Examples
open scoped InnerProductSpace ComplexConjugate
namespace Quantum.FixedSymmetric

variable {E F H K : Type} [Fintype K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {U W : Submodule ℂ E} {t : ℝ} {m : ℕ}

lemma rays (ht : t ∈ Icc (0:ℝ) 1) : Pair t (ray 1) (ray t) :=
  ⟨ray_unit ⟨zero_le_one,le_rfl⟩,ray_unit ht,ray_cross t⟩

lemma packets (ht : t ∈ Icc (0:ℝ) 1) (n : ℕ) :
    Pair (t^n) (packetInput n (ray 1)) (packetInput n (ray t)) :=
  ⟨packet_unit _ (rays ht).left,packet_unit _ (rays ht).right,
    by rw [packet_gram,ray_cross,Complex.ofReal_pow]⟩

/-- The two coefficients are coherent within each Kraus row. The row index
is discarded before the fixed physical memory is used. -/
def row (D : Encode (t^(m+1)) U W F) (R : OrthonormalBasis K ℂ F) (j : K) :
    E →ₗ[ℂ] V (Fin (m+2)) where
  toFun z := R.repr (D.l z) j • packetInput (m+1) (ray 1) +
    R.repr (D.r z) j • packetInput (m+1) (ray t)
  map_add' := by intros; simp [add_smul]; abel
  map_smul' := by intros; simp [smul_add,mul_smul]

lemma row_gram (ht : t ∈ Icc (0:ℝ) 1) (D : Encode (t^(m+1)) U W F)
    (R : OrthonormalBasis K ℂ F) (z w : E) :
    ∑ j, ⟪row D R j z,row D R j w⟫_ℂ = ⟪z,w⟫_ℂ := by
  have h := packets ht (m+1)
  simp only [row,LinearMap.coe_mk,AddHom.coe_mk,inner_add_left]
  simp only [inner_add_right]
  simp only [inner_smul_left]
  simp only [inner_smul_right,inner_self_eq_norm_sq_to_K,h.left,h.right,h.cross,h.flip.cross]
  simp [← mul_assoc,sum_add_distrib,← sum_mul,coef_gram]
  simpa only [Complex.ofReal_pow] using (D.gram z w).symm

def encoder (ht : t ∈ Icc (0:ℝ) 1) (D : Encode (t^(m+1)) U W F)
    (R : OrthonormalBasis K ℂ F) : Individual.Channel K E (V (Fin (m+2))) where
  A := row D R
  total z := by
    have e := congrArg Complex.re (row_gram ht D R z z)
    rw [Complex.re_sum] at e
    simp only [norm_sq_eq_re_inner (𝕜:=ℂ)]
    exact e

lemma memory_row (m : ℕ) (u : V Bool) (w : Word Bool m) :
    (symmetricMemory m).A w (packetInput (m+1) u) = prodAmp u.ofLp m w • u := by
  apply PiLp.ext
  intro i
  change (embed (m+1) (packetInput (m+1) u)).ofLp (i,w) = prodAmp u.ofLp m w * u.ofLp i
  exact (embed_packet (m+1) u (i,w)).trans (mul_comm _ _)

lemma amp_norm {u : V Bool} (hu : ‖u‖ = 1) (m : ℕ) :
    ∑ w, ‖prodAmp u.ofLp m w‖^2 = 1 := by
  have p := (symmetricMemory m).total (packetInput (m+1) u)
  simpa only [memory_row,norm_smul,hu,mul_one,packet_unit _ hu,one_pow] using p

def seed {x : H} (hx : ‖x‖ = 1) : V Bool →ₗᵢ[ℂ] Double H where
  toFun u := both (u.ofLp false • x) (u.ofLp true • x)
  map_add' := by intros; apply WithLp.ofLp_injective 2; simp [both,add_smul]
  map_smul' := by intros; apply WithLp.ofLp_injective 2; simp [both,mul_smul]
  norm_map' := by
    intro u
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖both (u.ofLp false • x) (u.ofLp true • x)‖^2 = _
    rw [both_norm,PiLp.norm_sq_eq_of_L2,Fintype.sum_bool]
    simp [norm_smul,hx,add_comm]

/-- A single decoder for both hypotheses, including the dependent case t = 1.
Tracing the flag out gives a two-Kraus channel to the next input space. -/
theorem decoder [FiniteDimensional ℂ H] (ht : t ∈ Icc (0:ℝ) 1) {x y : H} (xy : Pair t x y) :
    ∃ T : V Bool →ₗᵢ[ℂ] Double H, T (ray 1) = both x 0 ∧ T (ray t) = both y 0 := by
  let S := seed xy.left
  obtain ⟨L,a,b⟩ := pair_isometry (S (ray 1)) (S (ray t)) (both x 0) (both y 0)
    (by apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp; simp [(rays ht).left,xy.left])
    (by apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp; simp [(rays ht).right,xy.right])
    (by rw [S.inner_map_map,both_inner,ray_cross,xy.cross]; simp)
  exact ⟨L.comp S,a,b⟩

def decode (T : V Bool →ₗᵢ[ℂ] Double H) : Individual.Channel Bool (V Bool) H where
  A i := if i then rightMap T else leftMap T
  total z := by
    rw [Fintype.sum_bool,add_comm]
    change ‖(T z).fst‖^2 + ‖(T z).snd‖^2 = _
    rw [← WithLp.prod_norm_sq_eq_of_L2,T.norm_map]

/-- Only the one-qubit output of the Dicke channel reaches the decoder. -/
def store (m : ℕ) (P : Individual.Channel K E (V (Fin (m+2))))
    (L : Individual.Channel Bool (V Bool) H) (f : H → ℝ) : E → ℝ :=
  P.apply ((symmetricMemory m).apply (L.apply f))

lemma decode_pair {T : V Bool →ₗᵢ[ℂ] Double H} {x y : H}
    (a : T (ray 1) = both x 0) (b : T (ray t) = both y 0)
    {f : H → ℝ} (hf : Effect f) (u v : ℂ) :
    (decode T).apply f (u • ray 1 + v • ray t) = f (u • x + v • y) := by
  rw [Individual.Channel.apply,Fintype.sum_bool]
  change f (T _).snd + f (T _).fst = _
  simp [a,b,both,hf.zero]

lemma row_apply {T : V Bool →ₗᵢ[ℂ] Double H} {x y : H}
    (a : T (ray 1) = both x 0) (b : T (ray t) = both y 0)
    {f : H → ℝ} (hf : Effect f) (D : Encode (t^(m+1)) U W F)
    (R : OrthonormalBasis K ℂ F) (j : K) (z : E) (w : Word Bool m) :
    (decode T).apply f ((symmetricMemory m).A w (row D R j z)) =
      f ((R.repr (D.l z) j * prodAmp (ray 1).ofLp m w) • x +
        (R.repr (D.r z) j * prodAmp (ray t).ofLp m w) • y) := by
  simp only [row,LinearMap.coe_mk,AddHom.coe_mk,map_add,map_smul,memory_row,
    smul_smul,decode_pair a b hf]

lemma marginal (R : OrthonormalBasis K ℂ F) (z : F) {u : V Bool} (hu : ‖u‖ = 1)
    (m : ℕ) (c : ℝ) :
    ∑ j, ∑ w, ‖R.repr z j * prodAmp u.ofLp m w‖^2 * c = c * ‖z‖^2 := by
  simp only [norm_mul,mul_pow,← sum_mul,← mul_sum,amp_norm hu,mul_one,
    OrthonormalBasis.repr_apply_apply,R.sum_sq_norm_inner_right]
  ring

/-- The scalar effects of `Sharing.symmetricExtension` are implemented by
the actual Dicke memory. Both equalities hold on the entire input space. -/
theorem realizes [FiniteDimensional ℂ H] (ht : t ∈ Icc (0:ℝ) 1)
    (D : Encode (t^(m+1)) U W F) (R : OrthonormalBasis K ℂ F)
    {x y : H} (xy : Pair t x y) {f g : H → ℝ} (hf : Effect f) (hg : Effect g)
    (fx : f x = 0) (gy : g y = 0) :
    ∃ L : Individual.Channel Bool (V Bool) H,
      store m (encoder ht D R) L f = (fun z => f y * ‖D.r z‖^2) ∧
      store m (encoder ht D R) L g = (fun z => g x * ‖D.l z‖^2) := by
  obtain ⟨T,a,b⟩ := decoder ht xy
  refine ⟨decode T,?_,?_⟩
  · funext z
    change (∑ j, ∑ w, (decode T).apply f ((symmetricMemory m).A w (row D R j z))) = _
    simp only [row_apply a b hf,hf.kill x fx,hf.scale]
    exact marginal R (D.r z) (rays ht).right m (f y)
  · funext z
    change (∑ j, ∑ w, (decode T).apply g ((symmetricMemory m).A w (row D R j z))) = _
    have k (u v : ℂ) : g (u • x + v • y) = ‖u‖^2 * g x := by
      rw [add_comm,hg.kill y gy,hg.scale]
    simp only [row_apply a b hg,k]
    exact marginal R (D.l z) (rays ht).left m (g x)

end Quantum.FixedSymmetric
