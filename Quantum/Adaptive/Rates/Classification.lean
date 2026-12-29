import Quantum.Adaptive.General.GeneralRate
import Quantum.Adaptive.Exponential.Exponential

noncomputable section
open Set Filter Topology Quantum.Individual Quantum.Height Quantum.Cutoff
namespace Quantum.General

variable {E F I J : Type} [Fintype I] [Fintype J]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {A : Channel I E F} {B : Channel J E F} {d m n : ℕ}

def Exponential (p : ℕ → ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ k : ℕ, 0 < k → 0 < p k ∧
    c*k ≤ -Real.log (p k) ∧ -Real.log (p k) ≤ C*k

theorem stable_curve (e : LinearMap.id ∉ crossSpan (space A) (space B))
    (p : level (space A) (space B) n ≠ ⊥)
    (s : level (space A) (space B) (n+1) = level (space A) (space B) n) :
    Curve (curve A B) := by
  obtain ⟨δ,l,_,u⟩ := stable_perfect p s
  obtain ⟨κ,q,h⟩ := progress e
  exact of_hit (gain_unit e) (gain_order e) (gain_cont e) (fun t ht =>
    (lt_add_of_pos_right _ (mul_pos q (sub_pos.mpr ht.2))).trans_le (h t (Ico_subset_Icc_self ht)))
    ⟨1-δ,⟨sub_nonneg.mpr l.2,sub_lt_self _ l.1⟩,u⟩

theorem unrestricted_perfect (e : LinearMap.id ∉ crossSpan (space A) (space B))
    (p : level (space A) (space B) n ≠ ⊥)
    (s : level (space A) (space B) (n+1) = level (space A) (space B) n) :
    ∃ k : ℕ, 0 ∈ risks A B 1 k := by
  apply (infinite_cutoff e p s Nat.one_pos).1.mpr
  simpa using (stable_curve e p s).one_lt_cutoff

/-- Different numbers and weights of Kraus operators are allowed on either side. -/
theorem span_invariance {I' J' : Type} [Fintype I'] [Fintype J']
    {A' : Channel I' E F} {B' : Channel J' E F}
    (a : space A' = space A) (b : space B' = space B)
    (e : LinearMap.id ∉ crossSpan (space A) (space B))
    (h : HasHeight (space A) (space B) (d+1)) (hd : 1 < d+1) (hm : 0 < m)
    (fast : ↑(m:ℝ) < cutoff (curve A B)) :
    cutoff (curve A' B') = cutoff (curve A B) ∧ ∃ L : ℝ, 0 < L ∧
      Rate (optimum A B m) (d+1:ℕ) L ∧ Rate (optimum A' B' m) (d+1:ℕ) L := by
  have eq : curve A' B' = curve A B := by rw [curve,curve,a,b]
  have e' : LinearMap.id ∉ crossSpan (space A') (space B') := by rwa [a,b]
  have h' : HasHeight (space A') (space B') (d+1) := by rwa [a,b]
  obtain ⟨L,p,t,r⟩ := sharp_rate e h hd hm fast
  obtain ⟨L',_,t',r'⟩ := sharp_rate e' h' hd hm (by rwa [eq])
  simp only [step,eq] at t' t
  exact ⟨congrArg cutoff eq,L,p,r,tendsto_nhds_unique t' t ▸ r'⟩

/-- The three adaptive alternatives, with their respective geometric certificates. -/
theorem classification (d : channelAction A ≠ channelAction B) :
    ((LinearMap.id ∈ crossSpan (space A) (space B) ∨ HasHeight (space A) (space B) 1) ∧
      Exponential (optimum A B 1)) ∨
    (LinearMap.id ∉ crossSpan (space A) (space B) ∧
      (∃ j, level (space A) (space B) j ≠ ⊥ ∧ ∀ k,
        level (space A) (space B) (j+k) = level (space A) (space B) j) ∧
      ∃ k, 0 ∈ risks A B 1 k) ∨
    (LinearMap.id ∉ crossSpan (space A) (space B) ∧ ∃ h : ℕ, 2 ≤ h ∧
      HasHeight (space A) (space B) h ∧ ∃ L : ℝ, 0 < L ∧ Rate (optimum A B 1) h L) := by
  by_cases H : LinearMap.id ∈ crossSpan (space A) (space B) ∨ HasHeight (space A) (space B) 1
  · obtain ⟨c,C,p,q,r⟩ := exponential_rate d H
    exact .inl ⟨H,c,C,p,q,r 1 Nat.one_pos⟩
  obtain ⟨e,b⟩ := not_or.mp H
  right
  rcases dichotomy (space A) (space B) with ⟨j,_,h⟩ | ⟨j,_,p,s⟩
  · right
    obtain ⟨x,_,hx,_,_⟩ := born_separate d
    have pos : j ≠ 0 := by
      intro z
      have mem : x ∈ level (space A) (space B) j := by rw [z,level];trivial
      rw [h.1,Submodule.mem_bot] at mem
      simp [mem] at hx
    have big : j ≠ 1 := fun hj => b (hj ▸ h)
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos
    obtain ⟨L,l,_,r⟩ := unrestricted e h (by omega)
    exact ⟨e,k+1,by omega,h,L,l,r⟩
  · exact .inl ⟨e,⟨j,p,s⟩,unrestricted_perfect e p (s 1)⟩

end Quantum.General
