import Quantum.Spin.Ports.Intermediate
import Quantum.Spin.Records.Recovery

/-! # Recovering from a lost or reversed sign -/

/-! ## Port Plan -/

noncomputable section
open Real Finset Set
namespace Quantum.Spin.Ports

-- Fix the actual choices of controls before varying the recovery or decoder.
inductive Plan : (H : Type) → [NormedAddCommGroup H] → [InnerProductSpace ℂ H] → ℕ → Type 1 where
  | read {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [NormedAddCommGroup G] [InnerProductSpace ℂ G] (M : H →ₗᵢ[ℂ] Double G) : Plan H 0
  | call {n : ℕ} {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [NormedAddCommGroup G] [InnerProductSpace ℂ G] (T : Probe H G)
      (children : Bool → Bool → Plan G n) : Plan H (n+1)

namespace Plan
variable {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] {n i : ℕ}

def wrong (p : Bool) : {H : Type} → [NormedAddCommGroup H] → [InnerProductSpace ℂ H] →
    {n : ℕ} → Plan H n → H → ℝ
  | _,_,_,_,@Plan.read _ _ _ _ _ _ M => Circuit.fail M p
  | _,_,_,_,@Plan.call _ _ _ _ _ _ _ T F => follow T (fun l j p => wrong p (F l j)) p

def transfer : {H : Type} → [NormedAddCommGroup H] → [InnerProductSpace ℂ H] →
    {n : ℕ} → Plan H n → Raw balanced H n
  | _,_,_,_,@Plan.read _ _ _ _ _ _ M => .read M
  | _,_,_,_,@Plan.call _ _ _ _ _ _ _ T F => .call (reduce T) (fun l j => inert (transfer (F l j)))

theorem correct (C : Plan H n) (p : Bool) (x : H) : C.wrong p x = C.transfer.wrong p x := by
  induction C with
  | read M => rfl
  | call T F ih => simp only [wrong,follow,avg,transfer,Raw.wrong,ih,average]

theorem complete {f : Bool → H → ℝ} (h : Experiment H n f) : ∃ C : Plan H n, ∀ p x, f p x = C.wrong p x := by
  induction h with
  | read M => exact ⟨.read M,fun _ _ => rfl⟩
  | call T children ih =>
    choose C e using ih
    exact ⟨.call T C,fun p x => by simp only [e,wrong,follow,avg]⟩

def error (C : Plan H n) (x : H) := (C.wrong true x + C.wrong false x)/2

theorem probability (C : Plan H n) (x : H) : C.error x = C.transfer.error x 0 / 2 := by
  rw [error,correct,correct,Raw.error,add_zero,sub_zero]

inductive Blind : {H : Type} → [NormedAddCommGroup H] → [InnerProductSpace ℂ H] →
    {n : ℕ} → Plan H n → ℕ → Plan H n → Prop
  | here {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [NormedAddCommGroup G] [InnerProductSpace ℂ G] {n : ℕ} {T : Probe H G}
      {F : Bool → Bool → Plan G n} (V : Bool → Plan G n) :
      Blind (.call T F) 0 (.call T (fun l _ => V l))
  | next {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [NormedAddCommGroup G] [InnerProductSpace ℂ G] {n i : ℕ} {T : Probe H G}
      {F V : Bool → Bool → Plan G n} (child : ∀ l j, Blind (F l j) i (V l j)) :
      Blind (.call T F) (i+1) (.call T V)

inductive Erased : {H : Type} → [NormedAddCommGroup H] → [InnerProductSpace ℂ H] →
    {n : ℕ} → Raw balanced H n → ℕ → Raw balanced H n → Prop
  | here {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [NormedAddCommGroup G] [InnerProductSpace ℂ G] {n : ℕ} {T : Prep H G}
      {F : Bool → Bool → Raw balanced G n} (V : Bool → Raw balanced G n) :
      Erased (.call T F) 0 (.call T (fun l _ => V l))
  | next {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [NormedAddCommGroup G] [InnerProductSpace ℂ G] {n i : ℕ} {T : Prep H G}
      {F V : Bool → Bool → Raw balanced G n} (child : ∀ l j, Erased (F l j) i (V l j)) :
      Erased (.call T F) (i+1) (.call T V)

lemma Erased.copy {C V : Raw balanced H n} (h : Erased C i V) : Erased (inert C) i (inert V) := by
  induction h with
  | here V => rw [inert,inert];exact .here (fun l => inert (V l))
  | next _ ih => rw [inert,inert];exact .next ih

lemma Blind.convert {C V : Plan H n} (h : Blind C i V) : Erased C.transfer i V.transfer := by
  induction h with
  | here V => rw [transfer,transfer];exact .here (fun l => inert (V l).transfer)
  | next _ ih => rw [transfer,transfer];exact .next (fun l j => (ih l j).copy)

lemma Erased.recover {C V : Raw balanced H n} (h : Erased C i V) (x y : H) :
    Raw.Recover C x y i (V.error x y) := by
  induction h with
  | here V =>
    rw [Raw.error,Raw.wrong,Raw.wrong,← sum_add_distrib]
    simp only [← sum_add_distrib];exact .use V
  | next _ ih => rw [Raw.error_step];exact .later (fun l j => ih l j _ _)

/-- A continuation may use all surviving data or discard it and start a new experiment. -/
def recoveries (C : Plan H n) (x : H) (i : ℕ) :=
  {p | (∃ V, Blind C i V ∧ p = V.error x) ∨
    ∃ V : Plan Bit (n-(i+1)), p = V.error (front 1)}

theorem restart (C : Plan H n) (x : H) (hx : ‖x‖=1) (hi : i < n)
    (best : C.error x = Circuit.optimum balanced n) :
    IsLeast (recoveries C x i) (Circuit.optimum balanced (n-(i+1))) := by
  obtain ⟨f,h,e⟩ := (optimum (n-(i+1))).1
  obtain ⟨W,w⟩ := complete h
  refine ⟨Or.inr ⟨W,by rw [← e,error,w,w]⟩,?_⟩
  rintro _ (⟨V,h,rfl⟩|⟨V,rfl⟩)
  · rw [probability] at best ⊢
    exact (Raw.restart C.transfer x hx best hi).2 ⟨_,h.convert.recover x 0,rfl⟩
  · rw [probability]
    apply Raw.lower
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp;simp [front]

end Plan
end Quantum.Spin.Ports

end

/-! ## Port Noise -/

noncomputable section
open Real Set
namespace Quantum.Spin.Ports.Plan
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {n : ℕ}

inductive Decodes : {H : Type} → [NormedAddCommGroup H] → [InnerProductSpace ℂ H] →
    {n : ℕ} → Plan H n → Plan H n → Prop
  | here {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [NormedAddCommGroup G] [InnerProductSpace ℂ G] {T : Probe H G}
      {F V : Bool → Bool → Plan G 0} : Decodes (.call T F) (.call T V)
  | next {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [NormedAddCommGroup G] [InnerProductSpace ℂ G] {n : ℕ} {T : Probe H G}
      {F V : Bool → Bool → Plan G (n+1)} (child : ∀ l j, Decodes (F l j) (V l j)) :
      Decodes (.call T F) (.call T V)

lemma same (C : Plan H (n+1)) : Decodes C C := by
  induction n generalizing H with
  | zero => cases C;exact .here
  | succ n ih => cases C;exact .next (fun l j => ih _)

def reverseLast : {H : Type} → [NormedAddCommGroup H] → [InnerProductSpace ℂ H] →
    {n : ℕ} → Plan H n → Plan H n
  | _,_,_,_,@Plan.read _ _ _ _ _ _ M => .read M
  | _,_,_,_,@Plan.call 0 _ _ _ _ _ _ T F => .call T (fun l j => F l (!j))
  | _,_,_,_,@Plan.call (_+1) _ _ _ _ _ _ T F => .call T (fun l j => reverseLast (F l j))

lemma copy_decoder {C V : Raw balanced H n} (h : Raw.Decodes C V) : Raw.Decodes (inert C) (inert V) := by
  induction h with
  | here => rw [inert,inert];exact .here
  | later _ ih => rw [inert,inert];exact .later ih

lemma Decodes.convert {C V : Plan H n} (h : Decodes C V) : Raw.Decodes C.transfer V.transfer := by
  induction h with
  | here => rw [transfer,transfer];exact .here
  | next _ ih => rw [transfer,transfer];exact .later (fun l j => copy_decoder (ih l j))

lemma copy_flip (C : Raw balanced H n) : inert C.reverseLast = (inert C).reverseLast := by
  induction C with
  | read M => rfl
  | @call n H G _ _ _ _ T F ih =>
    cases n with
    | zero => rfl
    | succ n => simp only [Raw.reverseLast,inert,ih]

theorem convert_flip (C : Plan H n) : C.reverseLast.transfer = C.transfer.reverseLast := by
  induction C with
  | read M => rfl
  | @call n H G _ _ _ _ T F ih =>
    cases n with
    | zero => rfl
    | succ n => simp only [reverseLast,transfer,Raw.reverseLast,ih,copy_flip]

def noisy (C : Plan H n) (x : H) (p : ℝ) :=
  {a | ∃ V, Decodes C V ∧ a=(1-p)*V.error x + p*V.reverseLast.error x}

theorem sign_noise (C : Plan H (n+1)) (x : H) (hx : ‖x‖=1)
    (best : C.error x = Circuit.optimum balanced (n+1)) {p : ℝ} (hp : p ∈ Icc (0:ℝ) (1/2)) :
    IsLeast (noisy C x p) (p+(1-2*p)*Circuit.optimum balanced (n+1)) := by
  have e := best
  rw [probability] at e
  have eq (V : Plan H (n+1)) (h : Decodes C V) :
      (1-p)*V.error x + p*V.reverseLast.error x = p+(1-2*p)*V.error x := by
    have a := h.convert.swap x 0 (C.transfer.optimal_zero x hx e (Nat.lt_succ_self n))
    simp only [hx,one_pow,norm_zero,zero_pow (by decide : 2≠0),add_zero] at a
    rw [probability,probability,convert_flip]
    linear_combination p/2*a
  refine ⟨⟨C,same C,by rw [eq C (same C),best]⟩,?_⟩
  rintro _ ⟨V,h,rfl⟩
  rw [eq V h,probability]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (V.transfer.lower x hx) (by linarith [hp.2])) _

end Quantum.Spin.Ports.Plan

end
