import Quantum.Examples.Qutrit.QutritDeviceCore

noncomputable section
open Set Quantum.Height
open scoped InnerProductSpace
namespace Quantum.QutritDevice

variable {K H : Type} [Fintype K] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (P : Ref K ℂ ≃ₗᵢ[ℂ] H)

/-- Group reference amplitudes by the three qutrit coordinates. -/
def parts (x : K → Q) : Qutrit.Probe H :=
  ⟨P (vec fun i => (x i).fst.fst), P (vec fun i => (x i).fst.snd), P (vec fun i => (x i).snd)⟩

def pack (u : Qutrit.Probe H) (i : K) : Q := ket (P.symm u.x i) (P.symm u.y i) (P.symm u.z i)

lemma parts_pack (u : Qutrit.Probe H) : parts P (pack P u) = u := by
  change Qutrit.Probe.mk (P (P.symm u.x)) (P (P.symm u.y)) (P (P.symm u.z)) = u
  simp

lemma parts_mass (x : K → Q) : Qutrit.mass (parts P x) = mass x := by
  simp only [Qutrit.mass,parts,LinearIsometryEquiv.norm_map,vec_mass,mass,qnorm,
    Finset.sum_add_distrib]

lemma qdot (x y : Q) : ⟪x,y⟫_ℂ = ⟪x.fst.fst,y.fst.fst⟫_ℂ + ⟪x.fst.snd,y.fst.snd⟫_ℂ +
    ⟪x.snd,y.snd⟫_ℂ := by
  rw [WithLp.prod_inner_apply,WithLp.prod_inner_apply]
  rfl

lemma parts_dot (x y : K → Q) : Qutrit.score (parts P x) (parts P y) = (dot x y).re := by
  simp only [Qutrit.score,parts,LinearIsometryEquiv.inner_map_map,dot,PiLp.inner_apply,qdot,
    Finset.sum_add_distrib,Complex.add_re]
  rfl

/-- Embed in the padded output space used by the qutrit support calculation. -/
def pad : Ref K Q →ₗᵢ[ℂ] Double (Double H) where
  toFun z := both (both (parts P z.ofLp).x 0) (both (parts P z.ofLp).y (parts P z.ofLp).z)
  map_add' x y := by
    have e : parts P (x+y).ofLp = ⟨(parts P x.ofLp).x + (parts P y.ofLp).x,
        (parts P x.ofLp).y + (parts P y.ofLp).y, (parts P x.ofLp).z + (parts P y.ofLp).z⟩ := by
      simp only [parts,← map_add]; rfl
    rw [e]
    apply WithLp.ofLp_injective 2
    simp only [both,WithLp.ofLp_toLp,WithLp.ofLp_add,Prod.mk_add_mk,Prod.mk.injEq]
    constructor
    · apply WithLp.ofLp_injective 2; simp
    · rfl
  map_smul' c x := by
    have e : parts P (c • x).ofLp = ⟨c • (parts P x.ofLp).x, c • (parts P x.ofLp).y,
        c • (parts P x.ofLp).z⟩ := by
      simp only [parts,← map_smul]; rfl
    rw [e]
    apply WithLp.ofLp_injective 2
    simp only [both,WithLp.ofLp_toLp,WithLp.ofLp_smul,Prod.smul_mk,Prod.mk.injEq,
      RingHom.id_apply]
    constructor
    · apply WithLp.ofLp_injective 2; simp
    · rfl
  norm_map' z := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    have e : Qutrit.mass (parts P z.ofLp) = ‖z‖^2 := (parts_mass P z.ofLp).trans (vec_mass _).symm
    simp [← e,Qutrit.mass,add_assoc]

lemma pad_common (x : K → Q) : pad P (applied x common) = Qutrit.A (parts P x) := by
  change both (both (parts P x).z 0) (both (P (Qutrit.half (vec fun i => (x i).fst.fst)))
    (P 0)) = _
  rw [map_zero,Qutrit.half,map_smul]
  rfl

def signRow (p : Bool) (u : Qutrit.Probe H) := if p then Qutrit.plus u else Qutrit.minus u

lemma pad_signed (p : Bool) (x : K → Q) :
    pad P (applied x (signed p)) = signRow p (parts P x) := by
  cases p
  · change both (both (parts P x).y 0) (both (P 0)
      (P (-Qutrit.half (vec fun i => (x i).fst.fst)))) = _
    rw [map_zero,map_neg,Qutrit.half,map_smul]
    rfl
  · change both (both (parts P x).y 0) (both (P 0)
      (P (Qutrit.half (vec fun i => (x i).fst.fst)))) = _
    rw [map_zero,Qutrit.half,map_smul]
    rfl

lemma support_eq (p : Bool) (x : K → Q) :
    (support (space (device p)) x).map (pad P).toLinearMap =
    LinearMap.range (combine (Qutrit.A (parts P x)) (signRow p (parts P x))) := by
  ext z
  constructor
  · rintro ⟨_,⟨a,ha,rfl⟩,rfl⟩
    obtain ⟨c,d,rfl⟩ := rows ha
    refine ⟨(c,d),?_⟩
    simp [map_add,map_smul,pad_common,pad_signed,combine]
  · rintro ⟨⟨c,d⟩,rfl⟩
    have a := (space (device p)).smul_mem c (common_mem p)
    have b := (space (device p)).smul_mem d (signed_mem p)
    refine ⟨_,⟨_,(space (device p)).add_mem a b,rfl⟩,?_⟩
    simp [map_add,map_smul,pad_common,pad_signed,combine]

lemma angle_map {s : ℝ} (U V : Submodule ℂ (Ref K Q)) :
    Angle s (U.map (pad P).toLinearMap) (V.map (pad P).toLinearMap) ↔ Angle s U V := by
  constructor
  · intro h x hx y hy
    simpa using h (pad P x) ⟨x,hx,rfl⟩ (pad P y) ⟨y,hy,rfl⟩
  · rintro h _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    simpa using h x hx y hy

theorem bridge {s : ℝ} (hs : 0 ≤ s) (x y : K → Q) :
    Qutrit.feasible s (parts P x) (parts P y) ↔
    mass x = 1 ∧ mass y = 1 ∧ feasible (space plus) (space minus) (1-s) x y := by
  rw [Qutrit.feasible,parts_mass,parts_mass,support_test (by linarith),sub_sub_cancel,
    ← angle_map P,plus,minus,support_eq,support_eq]
  rfl

/-- The same scores are attainable with the physical channels and the coordinate probes. -/
theorem scores {s r : ℝ} (hs : 0 ≤ s) : r ∈ Qutrit.attained s ↔
    ∃ (I : Type) (_ : Fintype I) (x y : I → Q), mass x = 1 ∧ mass y = 1 ∧
      feasible (space plus) (space minus) (1-s) x y ∧ (dot x y).re = r := by
  constructor
  · rintro ⟨V,_,_,_,u,v,h,w⟩
    let R := (stdOrthonormalBasis ℂ V).repr.symm
    have t := (bridge R hs (pack R u) (pack R v)).mp (by simpa only [parts_pack] using h)
    refine ⟨_,inferInstance,pack R u,pack R v,t.1,t.2.1,t.2.2,?_⟩
    rw [← parts_dot R,parts_pack,parts_pack,w]
  · rintro ⟨I,_,x,y,a,b,h,w⟩
    let R := LinearIsometryEquiv.refl ℂ (Ref I ℂ)
    refine ⟨Ref I ℂ,inferInstance,inferInstance,inferInstance,parts R x,parts R y,
      (bridge R hs x y).mpr ⟨a,b,h⟩,?_⟩
    rw [parts_dot,w]

theorem excludes : LinearMap.id ∉ crossSpan (space plus) (space minus) := by
  intro e
  obtain ⟨I,_,x,y,_,_,h,w⟩ := (scores (s:=0) le_rfl).mp (Qutrit.optimum (by norm_num)).1
  rw [support_test (by norm_num),sub_sub_cancel] at h
  have k : dot x y = 0 := by
    apply no_seed e
    intro a ha b hb
    have z : ‖dot (a ∘ x) (b ∘ y)‖ ≤ (0:ℝ)*‖vec (a ∘ x)‖*‖vec (b ∘ y)‖ :=
      h _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
    simpa using z
  norm_num [k,Qutrit.gain] at w

theorem curve_eq {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : General.curve plus minus s = Qutrit.gain s := by
  apply le_antisymm
  · obtain ⟨x,y,a,b,h,w⟩ := optimal_pair excludes hs.1
    apply (Qutrit.optimum hs).2
    refine (scores hs.1).mpr ⟨_,inferInstance,x,y,a,b,h,?_⟩
    rw [w,Complex.ofReal_re]
  · obtain ⟨I,_,x,y,a,b,h,w⟩ := (scores hs.1).mp (Qutrit.optimum hs).1
    have k := gain_bound (by rw [a]; norm_num : 0 < mass x) (a.trans b.symm) h
    rwa [w,a,mul_one] at k

end Quantum.QutritDevice
