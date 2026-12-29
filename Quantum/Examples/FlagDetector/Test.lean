import Quantum.Foundations.Gram

noncomputable section
open scoped InnerProductSpace
namespace Quantum.Qubit
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Purified adaptive decision trees for an auxiliary three-flag device.
The two functions give conditional error masses on unnormalized vectors.
Only the second hypothesis produces flag two, so it is answered immediately. -/
inductive Test (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    ℕ → (E → ℝ) → (E → ℝ) → Prop where
  | stop (T : E →ₗᵢ[ℂ] Double E) : Test E 0 (fun x => ‖(T x).snd‖^2) (fun y => ‖(T y).fst‖^2)
  | call {n : ℕ} {a b c d : E → ℝ} (T : E →ₗᵢ[ℂ] Double E)
      (zero : Test E n a b) (one : Test E n c d) :
      Test E (n+1) (fun x => a (T x).fst + c (T x).snd)
        (fun y => b (T y).fst/2 + d ((T y).fst + (T y).snd)/3)

lemma mass (T : E →ₗᵢ[ℂ] Double E) (x : E) : ‖(T x).fst‖^2 + ‖(T x).snd‖^2 = ‖x‖^2 := by
  rw [← WithLp.prod_norm_sq_eq_of_L2, T.norm_map]

lemma completeness (a b : E) :
    ‖a‖^2/2 + ‖a+b‖^2/3 + ‖a - (2:ℂ) • b‖^2/6 = ‖a‖^2 + ‖b‖^2 := by
  rw [@norm_add_sq ℂ, @norm_sub_sq ℂ, norm_smul, inner_smul_right]
  norm_num
  ring

/-- Consequences of being a positive contraction used for the normalized-sum argument. -/
structure Effect (f : E → ℝ) : Prop where
  nn : ∀ x, 0 ≤ f x
  le : ∀ x, f x ≤ ‖x‖^2
  scale : ∀ (c : ℂ) x, f (c • x) = ‖c‖^2 * f x
  kill : ∀ x, f x = 0 → ∀ (c : ℂ) y, f (c • x + y) = f y

lemma Effect.zero {f : E → ℝ} (hf : Effect f) : f 0 = 0 :=
  le_antisymm (by simpa using hf.le 0) (hf.nn 0)

lemma stop_effect (T : E →ₗᵢ[ℂ] Double E) :
    Effect (fun x => ‖(T x).snd‖^2) ∧ Effect (fun y => ‖(T y).fst‖^2) := by
  constructor
  · refine ⟨fun _ => sq_nonneg _, fun x => ?_, fun c x => ?_, fun x hx c y => ?_⟩
    · linarith [mass T x, sq_nonneg ‖(T x).fst‖]
    · simp [norm_smul, mul_pow]
    · simp at hx
      simp [hx]
  · refine ⟨fun _ => sq_nonneg _, fun x => ?_, fun c x => ?_, fun x hx c y => ?_⟩
    · linarith [mass T x, sq_nonneg ‖(T x).snd‖]
    · simp [norm_smul, mul_pow]
    · simp at hx
      simp [hx]

theorem Test.effects {n : ℕ} {p q : E → ℝ} (t : Test E n p q) : Effect p ∧ Effect q := by
  induction t with
  | stop T => exact stop_effect T
  | @call n a b c d T _ _ ih₀ ih₁ =>
    obtain ⟨ha,hb⟩ := ih₀
    obtain ⟨hc,hd⟩ := ih₁
    constructor
    · refine ⟨fun _ => add_nonneg (ha.nn _) (hc.nn _), fun x => ?_, fun z x => ?_, fun x hx z y => ?_⟩
      · exact (add_le_add (ha.le _) (hc.le _)).trans_eq (mass T x)
      · simp [ha.scale,hc.scale,mul_add]
      · have u : a (T x).fst = 0 := by linarith [ha.nn (T x).fst,hc.nn (T x).snd]
        have v : c (T x).snd = 0 := by linarith [ha.nn (T x).fst,hc.nn (T x).snd]
        simp [ha.kill _ u, hc.kill _ v]
    · refine ⟨fun x => add_nonneg (div_nonneg (hb.nn _) (by norm_num))
          (div_nonneg (hd.nn _) (by norm_num)), fun x => ?_, fun z x => ?_, fun x hx z y => ?_⟩
      · linarith [hb.le (T x).fst, hd.le ((T x).fst + (T x).snd), mass T x,
          completeness (T x).fst (T x).snd, sq_nonneg ‖(T x).fst - (2:ℂ) • (T x).snd‖]
      · simp only [map_smul, WithLp.smul_fst, WithLp.smul_snd, ← smul_add, hb.scale, hd.scale]
        ring
      · have u : b (T x).fst = 0 := by linarith [hb.nn (T x).fst,hd.nn ((T x).fst+(T x).snd)]
        have v : d ((T x).fst+(T x).snd) = 0 := by linarith [hb.nn (T x).fst,hd.nn ((T x).fst+(T x).snd)]
        simp only [map_add, map_smul, WithLp.add_fst, WithLp.add_snd, WithLp.smul_fst,
          WithLp.smul_snd, hb.kill _ u]
        rw [add_add_add_comm, ← smul_add, hd.kill _ v]

omit [InnerProductSpace ℂ E] in
lemma norm_pair (a b : E) : ‖a‖^2 ≤ 2 * ‖a-b‖^2 + 2 * ‖b‖^2 := by
  have l : ‖a‖ ≤ ‖a-b‖ + ‖b‖ := by simpa using norm_add_le (a-b) b
  nlinarith [sq_nonneg (‖a-b‖-‖b‖), pow_le_pow_left₀ (norm_nonneg a) l 2]

/-- Dimension-free separation at every finite budget. -/
def penalty : ℕ → ℝ
  | 0 => 2
  | n+1 => 20 * penalty n ^ 2

lemma penalty_one (n : ℕ) : 1 ≤ penalty n := by
  induction n with
  | zero => norm_num [penalty]
  | succ n ih => rw [penalty]; nlinarith

lemma mass_sub (T : E →ₗᵢ[ℂ] Double E) (x y : E) :
    ‖(T x).fst - (T y).fst‖^2 + ‖(T x).snd - (T y).snd‖^2 = ‖x-y‖^2 := by
  simpa using mass T (x-y)

lemma step_arithmetic {k A B C X Y Z p q r s : ℝ}
    (hk : 1 ≤ k) (hx : 0 ≤ X) (hy : 0 ≤ Y) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hA : A ≤ k*(X+p+q)) (hB : B ≤ k*(Z+r+s)) (hC : C ≤ 2*X + 2*A)
    (hZ : Z ≤ 2*Y+2*C) : A+B ≤ 20*k^2 * ((X+Y)+(p+r)+(q/2+s/3)) := by
  have kp : 0 ≤ k := by linarith
  have kk : k ≤ k^2 := by nlinarith
  let D := (X+Y)+(p+r)+(q/2+s/3)
  have hd : 0 ≤ D := by unfold D; positivity
  have kd := mul_le_mul_of_nonneg_right hk hd
  have a : A ≤ 2 * (k*D) := by
    refine hA.trans ?_
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ kp
    unfold D
    linarith
  have b : Z+r+s ≤ 15*(k*D) := by
    have e : 2*Y+4*X+r+s ≤ 7*D := by unfold D; linarith
    linarith
  have f := mul_le_mul_of_nonneg_left b kp
  change A+B ≤ 20*k^2 * D
  linarith [mul_le_mul_of_nonneg_right kk hd, mul_nonneg (sq_nonneg k) hd]

theorem Test.uniform {n : ℕ} {p q : E → ℝ} (t : Test E n p q) (x y : E) :
    ‖x‖^2 ≤ penalty n * (‖x-y‖^2+p x+q y) := by
  induction t generalizing x y with
  | stop T =>
    rw [penalty]
    linarith [norm_pair (T x).fst (T y).fst,mass_sub T x y,mass T x,
      sq_nonneg ‖(T x).snd - (T y).snd‖,sq_nonneg ‖(T x).snd‖]
  | @call n a b c d T t₀ t₁ ih₀ ih₁ =>
    rw [penalty, ← mass T x, ← mass_sub T x y]
    apply step_arithmetic (penalty_one n) (sq_nonneg _) (sq_nonneg _)
      (t₀.effects.1.nn _) (t₀.effects.2.nn _) (t₁.effects.1.nn _) (t₁.effects.2.nn _)
      (ih₀ (T x).fst (T y).fst) (ih₁ (T x).snd ((T y).fst+(T y).snd))
      (show ‖(T y).fst‖^2 ≤ _ from by rw [norm_sub_rev (T x).fst]; exact norm_pair _ _)
    rw [← sub_sub, sub_right_comm]
    simpa [sub_neg_eq_add, norm_neg] using norm_pair ((T x).snd-(T y).snd-(T y).fst) (-(T y).fst)

theorem penalty_closed (n : ℕ) : 20 * penalty n = (40:ℝ)^(2^n : ℕ) := by
  induction n with
  | zero => norm_num [penalty]
  | succ n ih => rw [penalty, pow_succ 2 n, pow_mul, ← ih]; ring

theorem Test.lower {n : ℕ} {p q : E → ℝ} (t : Test E n p q) {x : E} (hx : ‖x‖ = 1) :
    10 / (40:ℝ)^(2^n : ℕ) ≤ (p x + q x)/2 := by
  have e := t.uniform x x
  simp only [hx,one_pow,sub_self,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,zero_add] at e
  rw [div_le_iff₀ (by positivity), ← penalty_closed]
  linarith

end Quantum.Qubit
