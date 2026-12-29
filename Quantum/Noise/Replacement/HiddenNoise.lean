import Quantum.Noise.Replacement.HiddenCircuit

noncomputable section
open Set Quantum.Individual Quantum.Crossover Quantum.Memory.Experiment.Reset
namespace Quantum.Hidden

variable {E F I J D : Type} [Fintype I] [Fintype J] [Fintype D]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  (A : Channel I E F) (B : Channel J E F) (W : Channel D E F)

def errors (n : ℕ) := {r : ℝ | ∃ (H : Type) (_ : NormedAddCommGroup H)
    (_ : InnerProductSpace ℂ H) (_ : FiniteDimensional ℂ H) (p q : H → ℝ) (x : H),
    Ideal A B H n p q ∧ ‖x‖ = 1 ∧ r = (p x + q x)/2}

def strategies (n : ℕ) := {R : Risk | ∃ (H : Type) (_ : NormedAddCommGroup H)
    (_ : InnerProductSpace ℂ H) (_ : FiniteDimensional ℂ H) (f g : List Bool → H → ℝ) (x : H),
    Circuit A B W H n f g ∧ ‖x‖ = 1 ∧ ∀ l : List Bool,
      R l = if l.length = n then (f l x + g l x)/2 else 0}

def clean (n : ℕ) := sInf (errors A B n)
def noisy (n : ℕ) (η : ℝ) := optimal (strategies A B W n) n η

lemma survival (l : List Bool) : surviving l ≤ l.length := by
  induction l with
  | nil => exact le_rfl
  | cons z l ih => cases z <;> simp only [surviving,List.length_cons] <;> omega

lemma full (n : ℕ) : surviving (List.replicate n false) = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,surviving,ih]

lemma empty (n : ℕ) : surviving (List.replicate n true) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,surviving,ih]

theorem realized {n : ℕ} {R : Risk} (h : R ∈ strategies A B W n) (l : List Bool)
    (hl : l.length = n) : R l ∈ errors A B (surviving l) := by
  obtain ⟨H,_,_,_,f,g,x,T,hx,e⟩ := h
  exact ⟨H,inferInstance,inferInstance,inferInstance,f l,g l,x,T.simulate l hl,hx,
    by rw [e,if_pos hl]⟩

theorem bounded {n : ℕ} {r : ℝ} (h : r ∈ errors A B n) : r ∈ Icc (0:ℝ) 1 := by
  obtain ⟨H,_,_,_,p,q,x,T,hx,rfl⟩ := h
  obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := T.cost x
  rw [hx] at b d
  exact ⟨by linarith,by linarith⟩

theorem exact_ideal (n : ℕ) : average 0 n '' strategies A B W n = errors A B n := by
  ext r
  constructor
  · rintro ⟨R,h,rfl⟩
    rw [zero]
    simpa only [full] using realized A B W h (List.replicate n false) (by simp)
  · rintro ⟨H,_,_,_,p,q,x,T,hx,rfl⟩
    obtain ⟨f,g,t,u,v⟩ := T.implement W
    refine ⟨fun l => if l.length = n then (f l x+g l x)/2 else 0,
      ⟨H,inferInstance,inferInstance,inferInstance,f,g,x,t,hx,fun _ => rfl⟩,?_⟩
    rw [zero];simp [u,v]

theorem model (n : ℕ) : DeviceModel n (strategies A B W n) where
  possible := by
    have u : (errors A B n).Nonempty :=
      ⟨_,ℂ,inferInstance,inferInstance,inferInstance,_,_,1,Ideal.stop injectFirst n,norm_one,rfl⟩
    rw [← exact_ideal A B W] at u
    exact u.of_image
  prob := by
    intro R h l
    by_cases hl : l.length = n
    · exact bounded A B (realized A B W h l hl)
    obtain ⟨H,_,_,_,f,g,x,T,hx,e⟩ := h
    simp [e,hl]
  simulate := by
    intro R h l hl
    change R l ∈ average 0 n '' strategies A B W n
    rw [exact_ideal]
    obtain ⟨H,_,_,_,p,q,x,T,hx,e⟩ := realized A B W h l hl
    have u := T.extra (n-surviving l)
    rw [Nat.add_sub_of_le ((survival l).trans_eq hl)] at u
    exact ⟨H,inferInstance,inferInstance,inferInstance,p,q,x,u,hx,e⟩
  erased := by
    intro R h
    obtain ⟨H,_,_,_,p,q,x,T,hx,e⟩ := realized A B W h (List.replicate n true) (by simp)
    rw [e,T.zero (empty n),hx,one_pow]

/-- Replacement noise bounds. The noise channel can be any fixed channel shared
by the two hypotheses. No simulation hypothesis remains. -/
theorem binomial {η : ℝ} (he : η ∈ Icc (0:ℝ) 1) (n : ℕ) :
    expectation η n (clean A B) ≤ noisy A B W n η ∧
    noisy A B W n η ≤ clean A B n + n*η := by
  apply (model A B W n).binomial he (I := errors A B)
  · exact fun _ => ⟨0,fun _ h => (bounded A B h).1⟩
  · exact fun _ h => realized A B W h
  · rw [optimal,exact_ideal]

theorem reset {η : ℝ} (he : η ∈ Icc (0:ℝ) 1) (n : ℕ) :
    max (clean A B n) (η^n/2) ≤ noisy A B W n η ∧ noisy A B W n η ≤ clean A B n + n*η := by
  have e : optimal (strategies A B W n) n 0 = clean A B n := by rw [optimal,exact_ideal,clean]
  simpa only [e,noisy] using (model A B W n).reset he

end Quantum.Hidden
