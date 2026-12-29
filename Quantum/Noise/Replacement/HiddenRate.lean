import Quantum.Noise.Replacement.HiddenAttain
import Quantum.Adaptive.Rates.Classification

noncomputable section
open Set Filter Topology Quantum.Individual Quantum.Height Quantum.General Quantum.Cutoff
namespace Quantum.Hidden
variable {E F I J D : Type} [Fintype I] [Fintype J] [Fintype D]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {A : Channel I E F} {B : Channel J E F} {d n : ℕ}

theorem exact_max (e : LinearMap.id ∉ crossSpan (space A) (space B)) (n : ℕ) :
    IsGreatest {t | reachable A B n t} ((curve A B)^[n] 0) := by
  obtain ⟨C,D⟩ := data e
  refine ⟨attain D n,?_⟩
  rintro s ⟨H,_,_,_,x,y,f,g,xy,T,fx,gy⟩
  rw [← update_one_receiver (curve A B)]
  have c := (step_cont D 1).iterate (step_maps D 1) n
  apply le_of_tendsto_of_tendsto (tendsto_const_nhds (x := s) (f := 𝓝[>] (0:ℝ)))
    ((c 0 (by simp)).tendsto.mono_left (le_inf nhdsWithin_le_nhds
      (le_principal_iff.mpr (Icc_mem_nhdsGT (by norm_num : (0:ℝ) < 1)))))
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1)] with u hu
  have l := T.line D (schedule D Nat.one_pos ⟨hu.1,hu.2.le⟩) x y
  rw [fx,gy,xy.cross,xy.left,xy.right,Complex.ofReal_re] at l
  norm_num at l
  linarith

theorem perfect (e : LinearMap.id ∉ crossSpan (space A) (space B))
    (p : level (space A) (space B) n ≠ ⊥)
    (s : level (space A) (space B) (n+1) = level (space A) (space B) n) :
    ∃ k : ℕ, 0 ∈ errors A B k := by
  obtain ⟨C,D⟩ := data e
  obtain ⟨k,hk⟩ := unrestricted_perfect e p s
  have u := (perfect_iff D Nat.one_pos k).mp hk
  rw [step,update_one_receiver] at u
  obtain ⟨z,hz,r⟩ := common_input (attain D k) (by rw [u];norm_num)
  rw [u] at r
  exact ⟨k,(show z = 0 by linarith [(bounded A B hz).1]) ▸ hz⟩

/-- The same leading coefficient for a circuit with a call budget and the
unrestricted one-receiver comparison. Each bound is proved in its own model. -/
theorem sharp_rate (e : LinearMap.id ∉ crossSpan (space A) (space B))
    (h : HasHeight (space A) (space B) (d+1)) (hd : 1 < d+1) :
    ∃ L : ℝ, 0 < L ∧ Tendsto (fun n : ℕ => Adaptive.loss ((curve A B)^[n] 0) /
      ((d+1:ℕ):ℝ)^n) atTop (𝓝 L) ∧ Rate (clean A B) (d+1:ℕ) L ∧ Rate (optimum A B 1) (d+1:ℕ) L := by
  obtain ⟨C,D⟩ := data e
  obtain ⟨M,κ,R⟩ := drift h hd e
  have fast : ↑((1:ℕ):ℝ) < cutoff (curve A B) := by simpa using (finite_curve e h hd).one_lt_cutoff
  obtain ⟨k,S⟩ := (finite_curve e h hd).drift R Nat.one_pos fast
  obtain ⟨_,_,_,_,u⟩ := gain_regular e R (near_one e h) Nat.one_pos S.gain
  obtain ⟨L,p,t,r⟩ := Adaptive.sharp_rate S u (one_div_pos.mpr (base_pos (E := E) D.pos Nat.one_pos))
    (m := 2*1-1) (lower D) (upper D)
  simp only [update_one_receiver] at t
  obtain ⟨L',_,t',r'⟩ := unrestricted e h hd
  exact ⟨L,p,t,r,tendsto_nhds_unique t' t ▸ r'⟩

end Quantum.Hidden
