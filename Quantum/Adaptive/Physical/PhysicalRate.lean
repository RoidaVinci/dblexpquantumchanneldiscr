import Quantum.Adaptive.Physical.PhysicalTree

noncomputable section
open Set Filter Topology Quantum.Height Quantum.Cutoff
open Quantum.Individual (Channel)
namespace Quantum.Physical

variable {E F I J : Type} [Fintype I] [Fintype J]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {A : Channel I E F} {B : Channel J E F} {m n d : ℕ}

def risks (A : Channel I E F) (B : Channel J E F) (m n : ℕ) : Set ℝ := {r | ∃ (H : Type)
    (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : FiniteDimensional ℂ H)
    (f g : H → ℝ) (x : H), Tree A B m H n false f g ∧ ‖x‖ = 1 ∧ r = (f x+g x)/2}

def optimum (A : Channel I E F) (B : Channel J E F) (m n : ℕ) := sInf (risks A B m n)

def overlaps (A : Channel I E F) (B : Channel J E F) (m n : ℕ) : Set ℝ := {s | ∃ (H : Type)
    (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : FiniteDimensional ℂ H)
    (f g : H → ℝ) (x y : H), Tree A B m H n false f g ∧ Qubit.Pair s x y ∧ f x = 0 ∧ g y = 0}

theorem fixed_subset : FixedSymmetric.risks A B m n ⊆ risks A B (m+1) n := by
  rintro z ⟨H,_,_,_,f,g,x,T,h,e⟩
  exact ⟨H,inferInstance,inferInstance,inferInstance,f,g,x,of_fixed T,h,e⟩

theorem risks_subset : risks A B m n ⊆ General.risks A B m n := by
  rintro z ⟨H,_,_,_,f,g,x,T,h,e⟩
  exact ⟨H,inferInstance,inferInstance,inferInstance,f,g,x,T.embed.1,h,e⟩

theorem bounded (A : Channel I E F) (B : Channel J E F) (m n : ℕ) :
    0 ∈ lowerBounds (risks A B m n) := fun _ h => General.bounded A B m n (risks_subset h)

theorem exact_max (e : LinearMap.id ∉ crossSpan (space A) (space B)) (hm : 0 < m) (n : ℕ) :
    IsGreatest (overlaps A B m n) ((General.step A B m)^[n] 0) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨H,_,_,_,x,y,f,g,xy,w,fx,gy⟩ := FixedSymmetric.achieve e k n
  obtain ⟨_,D⟩ := General.data e
  refine ⟨⟨H,inferInstance,inferInstance,inferInstance,f,g,x,y,of_fixed w.program,xy,fx,gy⟩,?_⟩
  rintro s ⟨G,_,_,_,a,b,u,v,T,uv,au,bv⟩
  exact T.embed.1.exact_upper D hm uv au bv

theorem perfect_iff (e : LinearMap.id ∉ crossSpan (space A) (space B)) (hm : 0 < m) (n : ℕ) :
    0 ∈ risks A B m n ↔ (General.step A B m)^[n] 0 = 1 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨_,D⟩ := General.data e
  rw [← General.perfect_iff D hm n]
  exact ⟨fun h => risks_subset h,fun h => fixed_subset (FixedSymmetric.perfect e k n h)⟩

theorem infinite_cutoff (e : LinearMap.id ∉ crossSpan (space A) (space B))
    (p : level (space A) (space B) n ≠ ⊥)
    (s : level (space A) (space B) (n+1) = level (space A) (space B) n) (hm : 0 < m) :
    (∃ k : ℕ, 0 ∈ risks A B m k) ↔ (m:ℝ) < cutoff (General.curve A B) := by
  obtain ⟨_,D⟩ := General.data e
  rw [← (General.infinite_cutoff e p s hm).1]
  exact exists_congr fun k => (perfect_iff e hm k).trans (General.perfect_iff D hm k).symm

theorem upper (e : LinearMap.id ∉ crossSpan (space A) (space B)) (hm : 0 < m) (n : ℕ) :
    ∃ z ∈ risks A B m n, z ≤ (1-(General.step A B m)^[n] 0)/2 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨r,hr,_,p⟩ := FixedSymmetric.upper e k n
  exact ⟨r,fixed_subset hr,p⟩

/-- The infimum over physical adaptive tests shares the sharp coefficient
with the full spectral comparison. -/
theorem sharp_rate (e : LinearMap.id ∉ crossSpan (space A) (space B))
    (h : HasHeight (space A) (space B) (d+1)) (hd : 1 < d+1) (hm : 0 < m)
    (fast : (m:ℝ) < cutoff (General.curve A B)) :
    ∃ L : ℝ, 0 < L ∧ Tendsto (fun n : ℕ => Adaptive.loss ((General.step A B m)^[n] 0) /
      ((d+1:ℕ):ℝ)^n) atTop (𝓝 L) ∧ Rate (optimum A B m) (d+1:ℕ) L ∧
      Rate (General.optimum A B m) (d+1:ℕ) L := by
  obtain ⟨C,D⟩ := General.data e
  obtain ⟨M,κ,R⟩ := drift h hd e
  obtain ⟨k,S⟩ := (finite_curve e h hd).drift R hm fast
  obtain ⟨_,_,_,_,u⟩ := gain_regular e R (near_one e h) hm S.gain
  choose z hz hi using upper e hm
  obtain ⟨L,l,q,r⟩ := Adaptive.sharp_rate S u (p := optimum A B m)
    (one_div_pos.mpr (General.base_pos (E := E) D.pos hm)) (m := 2*m-1)
    (fun n _ hs => le_csInf ⟨_,hz n⟩ (fun _ v => General.risk_lower D hm ⟨hs.1,hs.2.le⟩ n
      (risks_subset v))) (fun n => (csInf_le ⟨0,bounded A B m n⟩ (hz n)).trans (hi n))
  obtain ⟨L',_,q',r'⟩ := General.sharp_rate e h hd hm fast
  exact ⟨L,l,q,r,tendsto_nhds_unique q' q ▸ r'⟩

end Quantum.Physical
