import Quantum.Memory.Sharing.SharingForms

noncomputable section
open Finset Real Set Quantum.Qubit Quantum.Conversion
open scoped InnerProductSpace ComplexConjugate
namespace Quantum.Sharing

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

structure Encode (s : ℝ) (U V : Submodule ℂ E) (F : Type) [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] where
  l : E →ₗ[ℂ] F
  r : E →ₗ[ℂ] F
  gram : ∀ u v, ⟪u,v⟫_ℂ = ⟪l u,l v⟫_ℂ + ⟪l u,r v⟫_ℂ * s +
    (⟪r u,l v⟫_ℂ * s + ⟪r u,r v⟫_ℂ)
  onU : ∀ u ∈ U, r u = 0
  onV : ∀ v ∈ V, l v = 0

lemma make_encode [FiniteDimensional ℂ E] {U V : Submodule ℂ E} {s : ℝ}
    (hs : s ∈ Ico (0:ℝ) 1) (h : Angle s U V) :
    ∃ d : ℕ, Nonempty (Encode s U V (Wide E d)) := by
  obtain ⟨d,A,B,T,a,b⟩ := (support_conversion U V s (Ico_subset_Icc_self hs)).mpr h
  let t := √(1-s^2)
  have z : 0 < 1-s^2 := by nlinarith [hs.1,hs.2]
  have tp : 0 < t := sqrt_pos.mpr z
  have tn : (t:ℂ) ≠ 0 := by exact_mod_cast tp.ne'
  have ts : (t:ℂ)^2 = 1-(s:ℂ)^2 := by exact_mod_cast (sq_sqrt z.le)
  let R := (t:ℂ)⁻¹ • rightMap T
  let L := leftMap T - (s:ℂ) • R
  have rx (x : E) : (t:ℂ) • R x = (T x).snd := by
    change (t:ℂ) • (t:ℂ)⁻¹ • (T x).snd = _
    rw [smul_smul,mul_inv_cancel₀ tn,one_smul]
  have lx (x : E) : L x + (s:ℂ) • R x = (T x).fst := sub_add_cancel _ _
  refine ⟨d,⟨L,R,fun u v => ?_,fun u hu => ?_,fun v hv => ?_⟩⟩
  · rw [← T.inner_map_map,WithLp.prod_inner_apply]
    change ⟪(T u).fst,(T v).fst⟫_ℂ + ⟪(T u).snd,(T v).snd⟫_ℂ = _
    rw [← lx,← lx,← rx,← rx]
    simp only [inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,Complex.conj_ofReal]
    linear_combination ⟪R u,R v⟫_ℂ * ts
  · have j := a ⟨u,hu⟩
    change T u = _ at j
    change (t:ℂ)⁻¹ • (T u).snd = 0
    rw [j]; simp [injectFirst,both]
  · have j := b ⟨v,hv⟩
    change T v = _ at j
    change (T v).fst - (s:ℂ) • (t:ℂ)⁻¹ • (T v).snd = 0
    rw [j]
    change (s:ℂ) • B ⟨v,hv⟩ - (s:ℂ) • (t:ℂ)⁻¹ • (t:ℂ) • B ⟨v,hv⟩ = 0
    rw [inv_smul_smul₀ tn,sub_self]

variable {s : ℝ} {U V : Submodule ℂ E}

lemma Encode.norm (D : Encode s U V F) (x : E) :
    ‖x‖^2 = ‖D.l x‖^2 + ‖D.r x‖^2 + 2*s*(⟪D.l x,D.r x⟫_ℂ).re := by
  have e := congrArg Complex.re (D.gram x x)
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] at e
  rw [← inner_conj_symm (D.r x) (D.l x),Complex.conj_re] at e
  have sq (z : F) : (⟪z,z⟫_ℂ).re = ‖z‖^2 := norm_sq_eq_re_inner (𝕜 := ℂ) z |>.symm
  rw [sq,sq,show (⟪x,x⟫_ℂ).re = ‖x‖^2 from (norm_sq_eq_re_inner (𝕜 := ℂ) x).symm] at e
  linarith

lemma Encode.bounds (D : Encode s U V F) (x : E) :
    (1-s^2)*‖D.l x‖^2 ≤ ‖x‖^2 ∧ (1-s^2)*‖D.r x‖^2 ≤ ‖x‖^2 := by
  have a := sq_nonneg ‖D.l x + (s:ℂ) • D.r x‖
  have b := sq_nonneg ‖D.r x + (s:ℂ) • D.l x‖
  rw [@norm_add_sq ℂ,inner_smul_right] at a b
  simp [norm_smul,mul_pow,sq_abs] at a b
  rw [← inner_conj_symm (D.r x) (D.l x),Complex.conj_re] at b
  rw [D.norm]
  constructor <;> linarith

lemma residual_effect {x y : E} {t : ℝ} (xy : Pair t x y) {f : E → ℝ} (h : Effect f)
    (z : f x = 0) : f y ≤ 1-t^2 := by
  rw [← h.kill _ z (-(t:ℂ)) y,neg_smul,add_comm,← sub_eq_add_neg]
  apply (h.le _).trans
  rw [@norm_sub_sq ℂ,xy.right,unit_smul xy.left,inner_smul_right,xy.flip.cross]
  norm_num
  linarith

lemma post_good {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ F] (T : H →ₗ[ℂ] F) {t : ℝ} {m : ℕ}
    (ht : t ∈ Ico (0:ℝ) 1) (hm : 0 < m) (l : ∀ z, (1-(t^m)^2)*‖T z‖^2 ≤ ‖z‖^2)
    {x y : E} (xy : Pair t x y) {f : E → ℝ} (h : Effect f) (z : f x = 0) :
    Good (fun u => f y*‖T u‖^2) := by
  have w := (Form.sq T).scale (h.nn y)
  refine ⟨w.effect ?_,w⟩
  intro u
  have p : t^m ≤ t := by
    simpa using pow_le_pow_of_le_one ht.1 ht.2.le hm
  exact (mul_le_mul_of_nonneg_right ((residual_effect xy h z).trans
    (sub_le_sub_left (pow_le_pow_left₀ (pow_nonneg ht.1 m) p 2) _)) (sq_nonneg _)).trans (l u)

end Quantum.Sharing
