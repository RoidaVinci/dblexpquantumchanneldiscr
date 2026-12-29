import Quantum.Memory.Sharing.FixedSymmetricAttain
import Quantum.Adaptive.General.GeneralRate

noncomputable section
open Set Real Filter Topology Quantum.Height Quantum.Qubit Quantum.Cutoff
open Quantum.Individual (Channel)
namespace Quantum.FixedSymmetric

variable {E F I J : Type} [Fintype I] [Fintype J]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {A : Channel I E F} {B : Channel J E F} {t : ℝ} {m n d : ℕ}

/-- Physical risks for the fixed Dicke memory, at sharing level m+1. -/
def risks (A : Channel I E F) (B : Channel J E F) (m n : ℕ) : Set ℝ := {r | ∃ (H : Type)
    (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : FiniteDimensional ℂ H)
    (f g : H → ℝ) (x : H), Program A B m H n false f g ∧ ‖x‖ = 1 ∧ r = (f x+g x)/2}

theorem exact_max (e : LinearMap.id ∉ crossSpan (space A) (space B)) (m n : ℕ) :
    IsGreatest {s | attainable A B m n s} ((General.step A B (m+1))^[n] 0) := by
  obtain ⟨_,D⟩ := General.data e
  refine ⟨achieve e m n,?_⟩
  rintro s ⟨H,_,_,_,x,y,f,g,xy,w,fx,gy⟩
  exact w.tree.exact_upper D (Nat.succ_pos m) xy fx gy

theorem common (test : attainable A B m n t) (ht : 0 ≤ t) :
    ∃ z ∈ risks A B m n, z ∈ General.risks A B (m+1) n ∧ z ≤ (1-t)/2 := by
  obtain ⟨H,_,_,_,x,y,f,g,xy,w,fx,gy⟩ := test
  let r := √(2+2*t)
  have hr : 0 < r := by unfold r; positivity
  have rr : r^2 = 2+2*t := Real.sq_sqrt (by positivity)
  have u : ‖((r:ℂ)⁻¹)‖^2 = (2+2*t)⁻¹ := by simp [inv_pow,sq_abs,rr]
  let z := (r:ℂ)⁻¹ • (x+y)
  have hz : ‖z‖ = 1 := by
    apply sq_unit
    unfold z
    rw [norm_smul,mul_pow,u,@norm_add_sq ℂ,xy.cross,xy.left,xy.right]
    norm_num
    field_simp
    ring
  refine ⟨_,⟨H,inferInstance,inferInstance,inferInstance,f,g,z,w.program,hz,rfl⟩,
    ⟨H,inferInstance,inferInstance,inferInstance,f,g,z,w.tree,hz,rfl⟩,?_⟩
  unfold z
  rw [w.left.scale,w.right.scale,u,← mul_add,div_le_div_iff_of_pos_right (by norm_num : (0:ℝ) < 2),
    inv_mul_le_iff₀ (by positivity)]
  have k := kill_error xy.flip w.right.toEffect gy
  rw [add_comm y x] at k
  linarith only [kill_error xy w.left.toEffect fx,k]

/-- A fixed-memory implementation of the general nonasymptotic upper bound. -/
theorem upper (e : LinearMap.id ∉ crossSpan (space A) (space B)) (m n : ℕ) :
    ∃ z ∈ risks A B m n, z ∈ General.risks A B (m+1) n ∧
      z ≤ (1-(General.step A B (m+1))^[n] 0)/2 := by
  obtain ⟨_,D⟩ := General.data e
  exact common (achieve e m n)
    (((General.step_maps D (m+1)).iterate n) (by simp : (0:ℝ) ∈ Icc 0 1)).1

theorem perfect (e : LinearMap.id ∉ crossSpan (space A) (space B)) (m n : ℕ)
    (h : 0 ∈ General.risks A B (m+1) n) : 0 ∈ risks A B m n := by
  obtain ⟨_,D⟩ := General.data e
  have hit := (General.perfect_iff D (Nat.succ_pos m) n).mp h
  obtain ⟨z,hz,hg,q⟩ := upper e m n
  rw [hit] at q
  exact (show z = 0 by linarith [General.bounded A B (m+1) n hg]) ▸ hz

theorem infinite_height (e : LinearMap.id ∉ crossSpan (space A) (space B))
    (p : level (space A) (space B) n ≠ ⊥)
    (s : level (space A) (space B) (n+1) = level (space A) (space B) n)
    (fast : ((m+1:ℕ):ℝ) < cutoff (General.curve A B)) :
    ∃ k : ℕ, 0 ∈ risks A B m k := by
  obtain ⟨k,hk⟩ := (General.infinite_cutoff e p s (Nat.succ_pos m)).1.mpr fast
  exact ⟨k,perfect e m k hk⟩

/-- The constructed physical tests and the infimum over general shareable
tests have the very same positive leading coefficient. -/
theorem sharp_rate (e : LinearMap.id ∉ crossSpan (space A) (space B))
    (h : HasHeight (space A) (space B) (d+1)) (hd : 1 < d+1)
    (fast : ((m+1:ℕ):ℝ) < cutoff (General.curve A B)) :
    ∃ (p : ℕ → ℝ) (L : ℝ), (∀ n, p n ∈ risks A B m n) ∧ 0 < L ∧
      Tendsto (fun n : ℕ => Adaptive.loss ((General.step A B (m+1))^[n] 0) /
        ((d+1:ℕ):ℝ)^n) atTop (𝓝 L) ∧
      Rate p (d+1:ℕ) L ∧ Rate (General.optimum A B (m+1)) (d+1:ℕ) L := by
  choose p hp hg hi using upper e m
  have hm := Nat.succ_pos m
  obtain ⟨C,D⟩ := General.data e
  obtain ⟨M,κ,R⟩ := drift h hd e
  obtain ⟨k,S⟩ := (finite_curve e h hd).drift R hm fast
  obtain ⟨_,_,_,_,u⟩ := gain_regular e R (near_one e h) hm S.gain
  obtain ⟨L,l,q,r⟩ := Adaptive.sharp_rate S u
    (one_div_pos.mpr (General.base_pos (E := E) D.pos hm)) (m := 2*(m+1)-1)
    (fun n _ hs => General.risk_lower D hm ⟨hs.1,hs.2.le⟩ n (hg n)) hi
  obtain ⟨L',_,q',r'⟩ := General.sharp_rate e h hd hm fast
  exact ⟨p,L,hp,l,q,r,tendsto_nhds_unique q' q ▸ r'⟩

end Quantum.FixedSymmetric
