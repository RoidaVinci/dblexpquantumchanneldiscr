import Quantum.Adaptive.Height.Device

noncomputable section
open Finset Set Quantum.Individual Quantum.Sharing
open scoped InnerProductSpace
namespace Quantum.Height
variable {E F I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]

lemma tagged_dot (x y : I → E) (v w : J → E) (r : ℝ) :
    dot (tagged x v r true) (tagged y w r false) = dot x y := by
  simp [dot_sum,tagged,Fintype.sum_sum_type]

omit [Fintype I] [Fintype J] in
lemma tagged_map (x : I → E) (z : J → E) (r : ℝ) (l : Bool) (a : E →ₗ[ℂ] F) :
    a ∘ tagged x z r l = tagged (a ∘ x) (a ∘ z) r l := by
  funext i
  rcases i with i | (i | i) <;> cases l <;> simp [tagged]

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] {A : Channel I E F} {B : Channel J E F}

omit [FiniteDimensional ℂ F] in
lemma Controlled.weaken {C D : ℝ} (h : Controlled A C) (le : C ≤ D) : Controlled A D := by
  intro K _ p hp x a ha
  exact (h K p hp x a ha).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right le (mass_nn _)) ((after_good A hp).nn _))

def overhead (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (C : ℝ) : ℝ := 1 + 2*C * mass (tags (⊤ : Submodule ℂ E))

lemma overhead_pos {C : ℝ} (hc : 0 < C) : 0 < overhead E C := by
  have u := mass_nn (tags (⊤ : Submodule ℂ E))
  unfold overhead; positivity

set_option maxHeartbeats 800000 in
theorem device_line (e : LinearMap.id ∉ crossSpan (space A) (space B))
    {C s H : ℝ} (hc : 0 < C) (hA : Controlled A C) (hB : Controlled B C)
    (hs : s ∈ Ioc (0:ℝ) 1) (hH : 0 ≤ H) {p q : Ref K F → ℝ} (hp : Good p) (hq : Good q)
    (L : Qubit.Line s H p q) : Qubit.Line (gain (space A) (space B) s) (overhead E C * H / s)
      (after A p) (after B q) := by
  intro X Y
  let x := X.ofLp
  let y := Y.ofLp
  let z := tags (⊤ : Submodule ℂ E)
  let w := after A p X + after B q Y
  let r := H * C * w / s
  have ax := (after_good A hp).nn X
  have by' := (after_good B hq).nn Y
  have nw : 0 ≤ w := add_nonneg ax by'
  have sp := hs.1
  have nr : 0 ≤ r := by unfold r; positivity
  have sr : s*r = H*C*w := mul_div_cancel₀ _ sp.ne'
  have f : feasible (space A) (space B) (1-s) (tagged x z r true) (tagged y z r false) := by
    apply (homogeneous _ _).mpr
    intro a ha b hb
    rw [sub_sub_cancel,tagged_img _ _ nr,tagged_img _ _ nr,tagged_map,tagged_map,tagged_dot]
    have u := L (vec (a ∘ x)) (vec (b ∘ y))
    rw [vec_mass,vec_mass] at u
    have v := hA K p hp x a ha
    have w' := hB K q hq y b hb
    change _ ≤ C * mass (a ∘ z) * after A p X at v
    change _ ≤ C * mass (b ∘ z) * after B q Y at w'
    have l : p (vec (a ∘ x)) + q (vec (b ∘ y)) ≤ C * w * (mass (a ∘ z)+mass (b ∘ z)) := by
      unfold w
      linarith only [v,w',mul_nonneg (mul_nonneg hc.le (mass_nn (a ∘ z))) by',
        mul_nonneg (mul_nonneg hc.le (mass_nn (b ∘ z))) ax]
    unfold dot
    linarith only [u,mul_le_mul_of_nonneg_left l hH,
      congrArg (fun t => t*(mass (a ∘ z)+mass (b ∘ z))) sr]
  obtain ⟨a,b⟩ := gain_unit e (show s ∈ Icc (0:ℝ) 1 from ⟨sp.le,hs.2⟩)
  have t := balanced_bound a f
  rw [tagged_dot,tagged_mass _ _ nr,tagged_mass _ _ nr,← vec_mass x,← vec_mass y] at t
  change 2*(dot x y).re ≤ _ * (‖vec x‖^2+‖vec y‖^2) + overhead E C * H / s * w
  have b' := mul_le_mul_of_nonneg_right b (mul_nonneg nr (mass_nn z))
  have a' : overhead E C * H / s * w = H*w/s + 2*r*mass z := by
    unfold overhead r z;ring
  rw [a']
  linarith only [b',t,div_nonneg (mul_nonneg hH nw) sp.le]

end Quantum.Height
