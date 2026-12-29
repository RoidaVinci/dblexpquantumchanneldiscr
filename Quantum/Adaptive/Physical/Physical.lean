import Quantum.Adaptive.Physical.PhysicalExponential

noncomputable section
open Set Real Quantum.Height Quantum.Cutoff
open Quantum.Individual (Channel)
open Quantum.General (channelAction Exponential)
namespace Quantum.Physical

variable {E F I J : Type} [Fintype I] [Fintype J]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {A : Channel I E F} {B : Channel J E F} {m : ℕ}

theorem transfer (d : channelAction A ≠ channelAction B)
    (e : Exponential (General.optimum A B m)) : Exponential (optimum A B m) := by
  obtain ⟨_,C,_,p,t⟩ := e
  obtain ⟨q,hq,u⟩ := exponential_upper d
  refine ⟨-log q,C,neg_pos.mpr (log_neg hq.1 hq.2),p,fun n hn => ?_⟩
  obtain ⟨r,hr,a⟩ := u m n
  obtain ⟨v,_,b⟩ := t n hn
  have l : General.optimum A B m n ≤ optimum A B m n :=
    le_csInf ⟨r,hr⟩ (fun _ h => csInf_le ⟨0,General.bounded A B m n⟩ (risks_subset h))
  have w := v.trans_le l
  refine ⟨w,?_,(neg_le_neg (log_le_log v l)).trans b⟩
  have k : optimum A B m n ≤ q^n :=
    (csInf_le ⟨0,bounded A B m n⟩ hr).trans (a.trans (by linarith [pow_pos hq.1 n]))
  have s := log_le_log w k
  rw [log_pow] at s
  linarith only [s]

theorem exponential (d : channelAction A ≠ channelAction B)
    (e : LinearMap.id ∈ crossSpan (space A) (space B) ∨ HasHeight (space A) (space B) 1)
    (hm : 0 < m) : Exponential (optimum A B m) := by
  obtain ⟨c,C,h,k,r⟩ := General.exponential_rate d e
  exact transfer d ⟨c,C,h,k,r m hm⟩

theorem threshold_exponential (d : channelAction A ≠ channelAction B)
    (e : LinearMap.id ∉ crossSpan (space A) (space B))
    (h : level (space A) (space B) 1 ≠ ⊥) (hm : 0 < m)
    (slow : cutoff (General.curve A B) ≤ (m:ℝ)) : Exponential (optimum A B m) :=
  transfer d (General.threshold_exponential_rate d e h hm slow)

/-- The three alternatives for the physical one-receiver model. -/
theorem classification (d : channelAction A ≠ channelAction B) :
    ((LinearMap.id ∈ crossSpan (space A) (space B) ∨ HasHeight (space A) (space B) 1) ∧
      Exponential (optimum A B 1)) ∨
    (LinearMap.id ∉ crossSpan (space A) (space B) ∧
      (∃ j, level (space A) (space B) j ≠ ⊥ ∧ ∀ k,
        level (space A) (space B) (j+k) = level (space A) (space B) j) ∧
      ∃ k, 0 ∈ risks A B 1 k) ∨
    (LinearMap.id ∉ crossSpan (space A) (space B) ∧ ∃ h : ℕ, 2 ≤ h ∧
      HasHeight (space A) (space B) h ∧ ∃ L : ℝ, 0 < L ∧ Rate (optimum A B 1) h L) := by
  rcases General.classification d with ⟨h,l⟩ | ⟨e,s,k,r⟩ | ⟨e,j,h,l,_⟩
  · exact .inl ⟨h,transfer d l⟩
  · exact .inr (.inl ⟨e,s,k,fixed_subset (FixedSymmetric.perfect e 0 k r)⟩)
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    have fast : ↑((1:ℕ):ℝ) < cutoff (General.curve A B) := by
      simpa using (finite_curve e l h).one_lt_cutoff
    obtain ⟨L,p,_,r,_⟩ := sharp_rate e l h Nat.one_pos fast
    exact .inr (.inr ⟨e,i+1,h,l,L,p,r⟩)

end Quantum.Physical
