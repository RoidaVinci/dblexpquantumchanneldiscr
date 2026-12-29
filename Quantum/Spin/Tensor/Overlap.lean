import Quantum.Spin.Tensor.Realization
import Quantum.Foundations.Conversion

/-! # Qubit compression and arbitrary initial overlaps -/

/-! ## Compress -/

noncomputable section
open Real Finset
open scoped InnerProductSpace
namespace Quantum.Spin.Batch.Tensor
variable {b : ℕ}

abbrev Vector (b : ℕ) := EuclideanSpace ℂ (Word b)
abbrev Space (b : ℕ) := WithLp 2 (Vector b × Bit)
def register (x : Word b → ℂ) : Space b := WithLp.toLp 2 (WithLp.toLp 2 x,0)
def memory (b : ℕ) (q : Bit) : Space b := WithLp.toLp 2 (0,q)

lemma reg_sq (x : Word b → ℂ) : ‖register x‖^2 = ∑ w, ‖x w‖^2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖(WithLp.toLp 2 x : Vector b)‖^2+‖(0:Bit)‖^2 = _
  rw [PiLp.norm_sq_eq_of_L2,norm_zero,zero_pow (by decide : 2≠0),add_zero]

lemma mem_sq (q : Bit) : ‖memory b q‖^2 = ‖q‖^2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2];simp [memory]

lemma reg_orth {x y : Word b → ℂ} (h : DisjointPair x y) : ⟪register x,register y⟫_ℂ = 0 := by
  rw [WithLp.prod_inner_apply]
  change ⟪(WithLp.toLp 2 x : Vector b),WithLp.toLp 2 y⟫_ℂ + ⟪(0:Bit),0⟫_ℂ = 0
  rw [inner_zero_right,add_zero,PiLp.inner_apply]
  apply sum_eq_zero;intro w _
  change ⟪x w,y w⟫_ℂ = 0
  rcases h w with g|g <;> simp [g]

theorem qubit {x y : Word b → ℂ} (h : DisjointPair x y) {p m : ℝ}
    (a : (∑ w, ‖x w‖^2)=p) (d : (∑ w, ‖y w‖^2)=m) :
    (∃ U : Space b →ₗᵢ[ℂ] Space b, U (memory b (front p)) = register x ∧ U (memory b (Spin.back m)) = register y) ∧
    (∃ V : Space b →ₗᵢ[ℂ] Space b, V (register x) = memory b (front p) ∧ V (register y) = memory b (Spin.back m)) := by
  have hp : 0 ≤ p := a ▸ sum_nonneg fun w _ => sq_nonneg _
  have hm : 0 ≤ m := d ▸ sum_nonneg fun w _ => sq_nonneg _
  have first : ‖register x‖ = ‖memory b (front p)‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [reg_sq,a,mem_sq,front_sq hp]
  have second : ‖register y‖ = ‖memory b (Spin.back m)‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [reg_sq,d,mem_sq,back_sq hm]
  have third : ⟪register x,register y⟫_ℂ = ⟪memory b (front p),memory b (Spin.back m)⟫_ℂ := by
    rw [reg_orth h,WithLp.prod_inner_apply]
    change 0 = ⟪(0:Vector b),0⟫_ℂ + ⟪front p,Spin.back m⟫_ℂ
    rw [inner_zero_right,orth,zero_add]
  exact ⟨pair_isometry _ _ _ _ first.symm second.symm third.symm,
    pair_isometry _ _ _ _ first second third⟩

def left (x y : Word b → ℂ) (j : Result b) (w : Word b) :=
  (1/2:ℂ) • (plus w j (x w) (y w) + minus w j (x w) (y w))
def right (x y : Word b → ℂ) (j : Result b) (w : Word b) :=
  (1/2:ℂ) • (plus w j (x w) (y w) - minus w j (x w) (y w))

lemma disjoint_children {x y : Word b → ℂ} (h : DisjointPair x y) (j : Result b) :
    DisjointPair (left x y j) (right x y j) := by
  intro w
  rcases h w with e|e <;> rcases two_signs w j with v|v <;>
    simp [left,right,plus,minus,e,v,amp]

theorem compress {x y : Word b → ℂ} (h : DisjointPair x y) (j : Result b) :
    ∃ V : Space b →ₗᵢ[ℂ] Space b,
      V (register (left x y j)) = memory b (front (P x y j)) ∧
      V (register (right x y j)) = memory b (Spin.back (M x y j)) :=
  (qubit (disjoint_children h j) rfl rfl).2

end Quantum.Spin.Batch.Tensor

end

/-! ## Overlap -/

noncomputable section
open Real Set
open scoped InnerProductSpace
namespace Quantum.Spin.Batch.Tensor

def posMass (v : ℝ) := (1+v)/2
def negMass (v : ℝ) := (1-v)/2
def first (v : ℝ) := front (posMass v) + Spin.back (negMass v)
def second (v : ℝ) := front (posMass v) - Spin.back (negMass v)

lemma canonical {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) :
    ‖first v‖ = 1 ∧ ‖second v‖ = 1 ∧ ⟪first v,second v⟫_ℂ = v := by
  have a : 0 ≤ posMass v := by unfold posMass; linarith [hv.1]
  have b : 0 ≤ negMass v := by unfold negMass; linarith [hv.2]
  have c := orth (posMass v) (negMass v)
  have d : ⟪Spin.back (negMass v),front (posMass v)⟫_ℂ = 0 := by
    rw [← inner_eq_zero_symm]; exact c
  refine ⟨?_,?_,?_⟩
  · apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [first,@norm_add_sq ℂ,c,front_sq a,back_sq b];simp [posMass,negMass];ring
  · apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [second,@norm_sub_sq ℂ,c,front_sq a,back_sq b];simp [posMass,negMass];ring
  · rw [first,second,inner_add_left,inner_sub_right,inner_sub_right,c,d,
      inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K]
    change (↑‖front (posMass v)‖ : ℂ)^2-0+(0-(↑‖Spin.back (negMass v)‖ : ℂ)^2) = ↑v
    rw [← Complex.ofReal_pow,← Complex.ofReal_pow,front_sq a,back_sq b]
    unfold posMass negMass;push_cast;ring

/-- The two outputs factor as the desired qubit and a disposable flag. -/
def Transfer (v t : ℝ) : Prop :=
  ∃ (z : ℝ) (hz : z ∈ Icc (0:ℝ) 1) (U : Bit →ₗᵢ[ℂ] Double Bit),
    U (first v) = injectFirst (first t) ∧ U (second v) = Conversion.ray z hz (second t)

theorem increase {v t : ℝ} (hv : v ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc v 1) : Transfer v t := by
  obtain ⟨a,b,c⟩ := canonical hv
  obtain ⟨d,e,f⟩ := canonical (show t ∈ Icc (0:ℝ) 1 from ⟨hv.1.trans ht.1,ht.2⟩)
  obtain ⟨z,hz,h⟩ : ∃ z ∈ Icc (0:ℝ) 1, z*t=v := by
    rcases (hv.1.trans ht.1).eq_or_lt with g|g
    · exact ⟨0,⟨le_rfl,zero_le_one⟩,by linarith [ht.1,hv.1]⟩
    · exact ⟨v/t,⟨div_nonneg hv.1 g.le,(div_le_one g).mpr ht.1⟩,div_mul_cancel₀ _ g.ne'⟩
  obtain ⟨U,x,y⟩ := pair_isometry (injectFirst (first v)) (injectFirst (second v))
    (injectFirst (first t)) (Conversion.ray z hz (second t))
    (by simp [a,d]) (by simp [b,e])
    (by rw [LinearIsometry.inner_map_map,Conversion.dot_ray,c,f,← Complex.ofReal_mul,h])
  exact ⟨z,hz,U.comp injectFirst,x,y⟩

def value (s : List ℕ) (v : ℝ) := max 0 (posMass v/(schedule s).w-negMass v)

theorem printed_value (s : List ℕ) (v : ℝ) :
    value s v = max 0 (((1+1/(schedule s).w)*v-(1-1/(schedule s).w))/2) := by
  unfold value posMass negMass;congr 1;ring

theorem all_inputs (s : List ℕ) (good : ∀ i ∈ s, 1 ≤ i) {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) :
    ∃ t ∈ Icc v 1, Transfer v t ∧ Plan s (posMass t) (negMass t) (value s v) := by
  let w := (schedule s).w
  have hw : 1 ≤ w := (schedule s).ge
  have h0 : 0 < w := by linarith
  by_cases k : w*negMass v ≤ posMass v
  · have a : v ∈ Icc v 1 := ⟨le_rfl,hv.2⟩
    have b : negMass v ≤ posMass v/w := (le_div_iff₀ h0).mpr (by linarith)
    refine ⟨v,a,increase hv a,?_⟩
    rw [value,max_eq_right (sub_nonneg.mpr b)]
    exact build s good (by unfold negMass; linarith [hv.2]) k
  · let t := (w-1)/(w+1)
    have h1 : 0 < w+1 := by linarith
    have a : t ∈ Icc v 1 := by
      unfold posMass negMass at k
      exact ⟨(le_div_iff₀ h1).mpr (by linarith),(div_le_one h1).mpr (by linarith)⟩
    have b : w*negMass t = posMass t := by
      unfold negMass posMass t;field_simp;ring
    have c : posMass t/w = negMass t := (div_eq_iff h0.ne').mpr (by linarith)
    have d : posMass v/w ≤ negMass v := (div_le_iff₀ h0).mpr (by linarith)
    refine ⟨t,a,increase hv a,?_⟩
    rw [value,max_eq_left (sub_nonpos.mpr d),← sub_self (negMass t)]
    convert build s good (show 0 ≤ negMass t by unfold negMass; linarith [a.2]) b.le using 1
    rw [show posMass t/(schedule s).w = negMass t from c]

def costs (s : List ℕ) (v : ℝ) := {e | ∃ t ∈ Icc v 1,
  Transfer v t ∧ Test base (· = s) (posMass t) (negMass t) e}

theorem all_overlaps (s : List ℕ) (good : ∀ i ∈ s, 1 ≤ i) {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) :
    IsLeast (costs s v) (value s v) := by
  obtain ⟨t,h,u,a⟩ := all_inputs s good hv
  refine ⟨⟨t,h,u,a.test⟩,?_⟩
  rintro e ⟨z,hz,_,test⟩
  obtain ⟨_,he,r,rfl,pr⟩ := test.fixed
  rw [back_base] at pr
  have hw := (schedule r).ge
  apply max_le he
  rw [sub_le_iff_le_add,div_le_iff₀ (by linarith : 0 < (schedule r).w)]
  unfold posMass negMass at pr ⊢
  nlinarith only [pr,hz.1,mul_le_mul_of_nonneg_left hz.1 (show 0 ≤ (schedule r).w by linarith)]

end Quantum.Spin.Batch.Tensor

end
