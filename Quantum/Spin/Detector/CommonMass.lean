import Quantum.Memory.Sharing.SharingForms

/-! # What happens to the common output at zero overlap? -/

/-! ## Jump -/

noncomputable section
open Real Set Filter Topology Quantum.Sharing
namespace Quantum.Spin.Jump

/-- After correcting the reported sign, the two signs give identical blocks.
The coordinates in each block are A0, A1, B0 and B1. -/
abbrev H := EuclideanSpace ℂ (Fin 4)
def e (i : Fin 4) : H := EuclideanSpace.single i 1
def out (z : ℝ) (s : ℂ) (x : H) := z/2*‖x 0‖^2 +
  ‖(↑(√(z/2)):ℂ)*x 2 + s*(↑(√(1-z)):ℂ)*x 3‖^2

def masses (z : ℝ) := {r | ∃ p : H → ℝ, Form p ∧ (∀ x, p x ≤ out z 1 x) ∧
  (∀ x, p x ≤ out z (-1) x) ∧ r = ∑ i, p (e i)}

lemma coord {w : ℝ} (p : 0 ≤ w) (i : Fin 4) : Form (fun x : H => w*‖x i‖^2) :=
  (Form.sq (PiLp.proj 2 (fun _ : Fin 4 => ℂ) i).toLinearMap).scale p

lemma vanish {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) {p : H → ℝ} (h : Form p)
    (a : ∀ x, p x ≤ out z 1 x) (b : ∀ x, p x ≤ out z (-1) x) :
    p (e 2) = 0 ∧ p (e 3) = 0 := by
  obtain ⟨G,_,_,_,V,v⟩ := h
  let c := (↑(√(1-z)):ℂ) / (↑(√(z/2)):ℂ)
  have u : (↑(√(z/2)):ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (half_pos hz.1)).ne'
  have k : c ≠ 0 := div_ne_zero (by exact_mod_cast (Real.sqrt_pos.mpr (sub_pos.mpr hz.2)).ne') u
  have w : (↑(√(z/2)):ℂ)*c = ↑(√(1-z)) := mul_div_cancel₀ _ u
  simp at w
  have f (x : H) (q : p x ≤ 0) : V x = 0 := by
    have r : ‖V x‖^2 = 0 := le_antisymm (by rwa [← v]) (sq_nonneg _)
    simpa using r
  have r := f (c • e 2 - e 3) ((a _).trans (by simp +decide [out,e,w]))
  have t := f (c • e 2 + e 3) ((b _).trans (by simp +decide [out,e,w]))
  rw [map_sub,map_smul,sub_eq_zero] at r
  rw [map_add,map_smul,r,← two_smul ℂ] at t
  have y := (smul_eq_zero.mp t).resolve_left (by norm_num)
  rw [y] at r
  have x := (smul_eq_zero.mp r).resolve_left k
  simp [v,x,y]

theorem positive {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) : IsGreatest (masses z) (z/2) := by
  refine ⟨⟨_,coord (half_pos hz.1).le 0,fun x => le_add_of_nonneg_right (sq_nonneg _),
    fun x => le_add_of_nonneg_right (sq_nonneg _),?_⟩,?_⟩
  · simp +decide [Fin.sum_univ_four,e]
  · rintro r ⟨p,h,a,b,rfl⟩
    obtain ⟨x,y⟩ := vanish hz h a b
    have u := a (e 0)
    have v := a (e 1)
    simp +decide [out,e] at u v
    rw [Fin.sum_univ_four,x,y,add_zero,add_zero]
    exact (add_le_add u v).trans_eq (add_zero _)

theorem zero : IsGreatest (masses 0) 1 := by
  refine ⟨⟨_,coord zero_le_one 3,fun x => ?_,fun x => ?_,?_⟩,?_⟩
  · simp [out]
  · simp [out]
  · simp +decide [Fin.sum_univ_four,e]
  · rintro r ⟨p,h,a,b,rfl⟩
    refine (Finset.sum_le_sum fun i _ => a (e i)).trans_eq ?_
    simp +decide [Fin.sum_univ_four,out,e]

def M (z : ℝ) := sSup (masses z)

theorem discontinuous : ¬ ContinuousWithinAt M (Icc 0 1) 0 := by
  have lim : Tendsto M (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    apply (show Tendsto (fun z : ℝ => z/2) (𝓝[>] 0) (𝓝 0) by
      simpa using h.div_const (2:ℝ)).congr'
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1)] with z hz
    exact (positive hz).csSup_eq.symm
  intro h
  have eq := tendsto_nhds_unique lim (h.tendsto.mono_left (le_inf nhdsWithin_le_nhds
    (le_principal_iff.mpr (Icc_mem_nhdsGT (by norm_num : (0:ℝ) < 1)))))
  rw [M,zero.csSup_eq] at eq
  norm_num at eq

end Quantum.Spin.Jump

end

/-! ## Blocks -/

noncomputable section
open Real Set Quantum.Sharing
namespace Quantum.Spin.Jump

def block (z : ℝ) (s : ℂ) (x : Double H) := (out z s x.fst + out z s x.snd)/2

/-- Only the dominating outputs are block diagonal. The common form may
have arbitrary off-diagonal entries between the two signs. -/
def fullMasses (z : ℝ) := {r | ∃ p : Double H → ℝ, Form p ∧ (∀ x, p x ≤ block z 1 x) ∧
  (∀ x, p x ≤ block z (-1) x) ∧ r = ∑ i, (p (both (e i) 0) + p (both 0 (e i)))}

def injR : H →ₗ[ℂ] Double H where
  toFun x := both 0 x
  map_add' := by intros; apply WithLp.ofLp_injective 2; simp [both]
  map_smul' := by intros; apply WithLp.ofLp_injective 2; simp [both]

theorem full_eq (z : ℝ) : fullMasses z = masses z := by
  ext r
  constructor
  · rintro ⟨p,h,a,b,rfl⟩
    have bound (s : ℂ) (w : ∀ x, p x ≤ block z s x) (x : H) :
        p (both x 0) + p (both 0 x) ≤ out z s x := by
      refine (add_le_add (w _) (w _)).trans_eq ?_
      have e0 : out z s 0 = 0 := by simp [out]
      change (out z s x + out z s 0)/2 + (out z s 0 + out z s x)/2 = _
      rw [e0];ring
    exact ⟨_,(h.comp injectFirst.toLinearMap).add (h.comp injR),bound _ a,bound _ b,rfl⟩
  · rintro ⟨p,h,a,b,rfl⟩
    let I : Double H →ₗᵢ[ℂ] Double H := LinearIsometry.id
    have f := ((h.comp (leftMap I)).add (h.comp (rightMap I))).scale (by norm_num : 0 ≤ (1:ℝ)/2)
    have bound (s : ℂ) (w : ∀ x, p x ≤ out z s x) (x : Double H) :
        1/2*(p x.fst + p x.snd) ≤ block z s x := by
      rw [block,one_div,inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (add_le_add (w _) (w _)) (by norm_num)
    refine ⟨_,f,bound _ a,bound _ b,?_⟩
    have hz : p 0 = 0 := by obtain ⟨G,_,_,_,V,v⟩ := h; simp [v]
    apply Finset.sum_congr rfl
    intro i _
    change p (e i) = 1/2*(p (e i)+p 0) + 1/2*(p 0 + p (e i))
    rw [hz];ring

theorem full_jump : IsGreatest (fullMasses 0) 1 ∧
    (∀ z ∈ Ioo (0:ℝ) 1, IsGreatest (fullMasses z) (z/2)) ∧
    ¬ ContinuousWithinAt (fun z => sSup (fullMasses z)) (Icc 0 1) 0 := by
  simp only [full_eq]
  exact ⟨zero,fun _ h => positive h,discontinuous⟩

end Quantum.Spin.Jump

end
