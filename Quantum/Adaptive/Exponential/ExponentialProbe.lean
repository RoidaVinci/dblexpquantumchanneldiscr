import Quantum.Adaptive.Exponential.ExponentialHeight

noncomputable section
open Finset Real Set Quantum.Individual Quantum.Sharing Quantum.Height
open scoped InnerProductSpace ComplexConjugate
namespace Quantum.General

variable {E F H I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  {A : Channel I E F} {B : Channel J E F} {m n : ℕ}

/-- A fresh copy of the input is prepared after each classical observation. -/
theorem Tree.prepare {f g : H → ℝ} (tree : Tree A B m H n false f g)
    (hf : Good f) (hg : Good g) {x : H} (hx : ‖x‖ = 1) :
    Tree A B m ℂ n true (fun z => f x*‖z‖^2) (fun z => g x*‖z‖^2) := by
  obtain ⟨U⟩ := hf.form.diagonal
  obtain ⟨V⟩ := hg.form.diagonal
  let D : Encode ((1:ℝ)^m) (⊤ : Submodule ℂ ℂ) ⊥ ℂ :=
    { l := LinearMap.id
      r := 0
      gram := by simp
      onU := by simp
      onV := by simp }
  have one : Qubit.Pair 1 x x := ⟨hx,hx,by simp [inner_self_eq_norm_sq_to_K,hx]⟩
  let R := stdOrthonormalBasis ℂ ℂ
  have cost {q : H → ℝ} (Q : Diagonal (Fin (Module.finrank ℂ H)) q) (u : ℂ) :
      ∑ j, energy (total Q.cost 0 m) (joint D R Q.basis x x u j) = (m:ℝ)*(q x * ‖u‖^2) := by
    simp only [joint,packet,D,LinearMap.zero_apply,map_zero,PiLp.zero_apply,zero_smul,add_zero,
      LinearMap.id_apply,energy_scale,Q.prod_energy hx,← Finset.sum_mul,
      OrthonormalBasis.repr_apply_apply,R.sum_sq_norm_inner_right]
    ring
  refine Tree.memory U V (K := Fin (Module.finrank ℂ ℂ)) ?_ tree
  refine ⟨joint D R U.basis x x,joint D R V.basis x x,joint_norm D R U.basis one,
    joint_norm D R V.basis one,?_,cost U,cost V⟩
  intro u v
  have e := congrArg Complex.re (joint_gram D R U.basis V.basis one u v)
  simpa only [Complex.re_sum,Sharing.dot,cross] using e

omit [FiniteDimensional ℂ H] in
def readout (R : OrthonormalBasis L ℂ H) (i : L) : H →ₗ[ℂ] ℂ where
  toFun z := R.repr z i
  map_add' := by simp
  map_smul' := by simp

omit [FiniteDimensional ℂ H] in
lemma readout_total (R : OrthonormalBasis L ℂ H) (x : H) :
    ∑ i, ‖readout R i x‖^2 = ‖x‖^2 := by
  simp only [readout,LinearMap.coe_mk,AddHom.coe_mk,OrthonormalBasis.repr_apply_apply,
    R.sum_sq_norm_inner_right]

omit [FiniteDimensional ℂ H] in
lemma readout_gram (R : OrthonormalBasis L ℂ H) (x y : H) :
    ∑ i, (⟪readout R i x,readout R i y⟫_ℂ).re = (⟪x,y⟫_ℂ).re := by
  have h := congrArg Complex.re (coef_gram R x y)
  rw [Complex.re_sum] at h
  simpa only [readout,LinearMap.coe_mk,AddHom.coe_mk,RCLike.inner_apply,mul_comm] using h

def pay (R : OrthonormalBasis L ℂ H) (w : L → ℝ) (x : H) :=
  ∑ i, w i * ‖readout R i x‖^2

omit [FiniteDimensional ℂ H] in
theorem pay_good (R : OrthonormalBasis L ℂ H) {w : L → ℝ} (hw : ∀ i, w i ∈ Icc (0:ℝ) 1) :
    Good (pay R w) := by
  let U : L → H →ₗ[ℂ] ℂ := fun i => (↑(√(w i)) : ℂ) • readout R i
  have f : Form (pay R w) := by
    refine ⟨_,inferInstance,inferInstance,inferInstance,stack U,fun x => ?_⟩
    rw [stack_sq]
    apply sum_congr rfl
    intro i _
    simp [U,mul_pow,sq_abs,sq_sqrt (hw i).1]
  refine ⟨f.effect ?_,f⟩
  intro x
  exact (sum_le_sum (s := univ) fun i _ => mul_le_of_le_one_left (sq_nonneg ‖readout R i x‖)
    (hw i).2).trans_eq (readout_total R x)

def outcome (A : Channel I E F) (R : OrthonormalBasis L ℂ (Ref K F)) (x : Ref K E) (i : L) :=
  ∑ j, ‖readout R i (amplify (A.A j) x)‖^2

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
lemma outcome_nn (A : Channel I E F) (R : OrthonormalBasis L ℂ (Ref K F)) (x : Ref K E) (i : L) :
    0 ≤ outcome A R x i := sum_nonneg fun _ _ => sq_nonneg _

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
lemma outcome_sum (A : Channel I E F) (R : OrthonormalBasis L ℂ (Ref K F))
    {x : Ref K E} (hx : ‖x‖ = 1) : ∑ i, outcome A R x i = 1 := by
  unfold outcome
  rw [sum_comm]
  simp only [readout_total,amplify_total,hx,one_pow]

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
lemma after_pay (A : Channel I E F) (R : OrthonormalBasis L ℂ (Ref K F)) (x : Ref K E)
    (w : L → ℝ) : after A (pay R w) x = ∑ i, w i * outcome A R x i := by
  unfold after pay outcome
  rw [sum_comm]
  simp only [mul_sum]

def affinity (p q : L → ℝ) := ∑ i, √(p i)*√(q i)

lemma affinity_lt {p q : L → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (u : ∑ i, p i = 1) (v : ∑ i, q i = 1) (e : p ≠ q) : affinity p q < 1 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp e
  have b : √(p i) ≠ √(q i) := by
    intro h
    apply hi
    rw [← sq_sqrt (hp i),h,sq_sqrt (hq i)]
  have z : 0 < ∑ j, (√(p j)-√(q j))^2 :=
    sum_pos' (fun j _ => sq_nonneg _) ⟨i,mem_univ i,sq_pos_of_ne_zero (sub_ne_zero.mpr b)⟩
  have h (j) : (√(p j)-√(q j))^2 = p j + q j - 2*(√(p j)*√(q j)) := by
    linarith only [sq_sqrt (hp j),sq_sqrt (hq j)]
  simp only [h,sum_sub_distrib,sum_add_distrib,u,v,← mul_sum] at z
  unfold affinity
  linarith only [z]

lemma choose_lower {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ b) :
    a ≤ √a*√b := by
  calc
    a = √a*√a := by rw [← sq,sq_sqrt ha]
    _ ≤ √a*√b := mul_le_mul_of_nonneg_left (sqrt_le_sqrt h) (sqrt_nonneg a)

lemma choose_stop (A : Channel I E F) (B : Channel J E F) (m : ℕ)
    {x : H} (hx : ‖x‖ = 1) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ f g : H → ℝ, Tree A B m H 0 false f g ∧ Good f ∧ Good g ∧ a*f x + b*g x ≤ √a*√b := by
  have z (T : H →ₗᵢ[ℂ] Double H) : Good (fun y => ‖(T y).snd‖^2) ∧
      Good (fun y => ‖(T y).fst‖^2) :=
    ⟨⟨(Qubit.stop_effect T).1,Form.sq (rightMap T)⟩,⟨(Qubit.stop_effect T).2,Form.sq (leftMap T)⟩⟩
  rcases le_total a b with h|h
  · refine ⟨_,_,Tree.stop Qubit.injectSecond false,(z _).1,(z _).2,?_⟩
    simpa [Qubit.injectSecond,both,hx] using choose_lower ha h
  · refine ⟨_,_,Tree.stop injectFirst false,(z _).1,(z _).2,?_⟩
    simpa [injectFirst,both,hx,mul_comm] using choose_lower hb h

lemma weighted_sum (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (p q f g : L → ℝ) (n : ℕ)
    (h : ∀ i, (a*p i)*f i + (b*q i)*g i ≤ √(a*p i)*√(b*q i)*affinity p q ^ n) :
    a*(∑ i, f i*p i) + b*(∑ i, g i*q i) ≤ √a*√b*affinity p q ^ (n+1) := by
  rw [pow_succ',← mul_assoc,show affinity p q = ∑ i, √(p i)*√(q i) from rfl,
    mul_sum,mul_sum,mul_sum,sum_mul,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have z := h i
  rw [sqrt_mul ha,sqrt_mul hb] at z
  unfold affinity at z
  linarith only [z]

theorem repeated_test (A : Channel I E F) (B : Channel J E F) (m : ℕ)
    (R : OrthonormalBasis L ℂ (Ref K F)) {x : Ref K E} (hx : ‖x‖ = 1) (n : ℕ) :
    ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → ∃ f g : Ref K E → ℝ,
      Tree A B m (Ref K E) n false f g ∧ Good f ∧ Good g ∧
      a*f x + b*g x ≤ √a*√b*affinity (outcome A R x) (outcome B R x) ^ n := by
  induction n with
  | zero =>
    intro a b ha hb
    simpa only [pow_zero,mul_one] using choose_stop A B m hx ha hb
  | succ n ih =>
    intro a b ha hb
    choose f g h using fun i => ih (a*outcome A R x i) (b*outcome B R x i)
      (mul_nonneg ha (outcome_nn A R x i)) (mul_nonneg hb (outcome_nn B R x i))
    let c := fun i => f i x
    let d := fun i => g i x
    have nn {u : Ref K E → ℝ} (z : Good u) : u x ∈ Icc (0:ℝ) 1 :=
      ⟨z.nn _,by simpa only [hx,one_pow] using z.le x⟩
    have pc : Good (pay R c) := pay_good R (fun i => nn (h i).2.1)
    have pd : Good (pay R d) := pay_good R (fun i => nn (h i).2.2.1)
    have tr : Tree A B m (Ref K F) n true (pay R c) (pay R d) :=
      Tree.record (fun i => readout R i) (fun i z => c i*‖z‖^2) (fun i z => d i*‖z‖^2)
        (readout_total R) (readout_gram R)
        (fun i => (h i).1.prepare (h i).2.1 (h i).2.2.1 hx)
    refine ⟨_,_,Tree.device pc pd tr,after_good A pc,after_good B pd,?_⟩
    rw [after_pay,after_pay]
    exact weighted_sum a b ha hb _ _ c d n (fun i => (h i).2.2.2)

theorem probe_risk (A : Channel I E F) (B : Channel J E F) (m n : ℕ)
    (R : OrthonormalBasis L ℂ (Ref K F)) {x : Ref K E} (hx : ‖x‖ = 1) :
    ∃ r ∈ risks A B m n, r ≤ affinity (outcome A R x) (outcome B R x) ^ n / 2 := by
  obtain ⟨f,g,tree,_,_,h⟩ := repeated_test A B m R hx n 1 1 zero_le_one zero_le_one
  refine ⟨_,⟨_,inferInstance,inferInstance,inferInstance,f,g,x,tree,hx,rfl⟩,?_⟩
  simp only [sqrt_one,one_mul] at h
  exact div_le_div_of_nonneg_right h (by norm_num)

end Quantum.General
