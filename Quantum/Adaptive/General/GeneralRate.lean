import Quantum.Adaptive.General.GeneralCutoff
import Quantum.Adaptive.Geometry.GainRegular

noncomputable section
open Set Filter Topology Quantum.Individual Quantum.Height Quantum.Cutoff
namespace Quantum.General
variable {E F I J : Type} [Fintype I] [Fintype J]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {A : Channel I E F} {B : Channel J E F} {d m : ℕ}

theorem sharp_rate (e : LinearMap.id ∉ crossSpan (space A) (space B))
    (h : HasHeight (space A) (space B) (d+1)) (hd : 1 < d+1) (hm : 0 < m)
    (fast : ↑(m:ℝ) < cutoff (curve A B)) :
    ∃ L : ℝ, 0 < L ∧ Tendsto (fun n : ℕ => Adaptive.loss ((step A B m)^[n] 0) /
      ((d+1:ℕ):ℝ)^n) atTop (𝓝 L) ∧ Rate (optimum A B m) (d+1:ℕ) L := by
  obtain ⟨C,D⟩ := data e
  obtain ⟨M,κ,R⟩ := drift h hd e
  obtain ⟨k,S⟩ := (finite_curve e h hd).drift R hm fast
  obtain ⟨_,_,_,_,u⟩ := gain_regular e R (near_one e h) hm S.gain
  exact Adaptive.sharp_rate S u (one_div_pos.mpr (base_pos (E := E) D.pos hm))
    (m := 2*m-1) (fun n => (bounds D hm n).1) (fun n => (bounds D hm n).2)

theorem unrestricted (e : LinearMap.id ∉ crossSpan (space A) (space B))
    (h : HasHeight (space A) (space B) (d+1)) (hd : 1 < d+1) :
    ∃ L : ℝ, 0 < L ∧ Tendsto (fun n : ℕ => Adaptive.loss ((curve A B)^[n] 0) /
      ((d+1:ℕ):ℝ)^n) atTop (𝓝 L) ∧ Rate (optimum A B 1) (d+1:ℕ) L := by
  have r := sharp_rate e h hd Nat.one_pos (by simpa using (finite_curve e h hd).one_lt_cutoff)
  simpa only [step,update_one_receiver] using r

end Quantum.General
