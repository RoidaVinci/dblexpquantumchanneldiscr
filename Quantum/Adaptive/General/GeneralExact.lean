import Quantum.Adaptive.General.GeneralLine
import Quantum.Adaptive.Geometry.Endpoint

noncomputable section
open Set Filter Topology Quantum.Individual Quantum.Height
open scoped InnerProductSpace
namespace Quantum.General
variable {E F I J H : Type} [Fintype I] [Fintype J]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  {A : Channel I E F} {B : Channel J E F} {C : ℝ} {m n : ℕ}

theorem step_maps (D : Data A B C) (m : ℕ) : MapsTo (step A B m) (Icc (0:ℝ) 1) (Icc 0 1) :=
  fun _ ht => gain_unit D.exclude (Cutoff.pow_cc m ht)

theorem step_cont (D : Data A B C) (m : ℕ) : ContinuousOn (step A B m) (Icc (0:ℝ) 1) := by
  have c : ContinuousOn (curve A B) (Icc (0:ℝ) 1) := by
    intro s hs
    rcases hs.1.eq_or_lt with rfl | p
    · exact gain_cont_zero D.exclude
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨ε*s,mul_pos hε p,fun t ht h => ?_⟩
    rw [Real.dist_eq] at h ⊢
    exact lt_of_mul_lt_mul_right ((gain_dist D.exclude p ht.1).trans_lt h) p.le
  exact c.comp (continuousOn_id.pow m) (fun _ h => Cutoff.pow_cc m h)

theorem Tree.exact_upper {s : ℝ} {x y : H} {f g : H → ℝ}
    (tree : Tree A B m H n false f g) (D : Data A B C) (hm : 0 < m)
    (xy : Qubit.Pair s x y) (fx : f x = 0) (gy : g y = 0) : s ≤ (step A B m)^[n] 0 := by
  have c := (step_cont D m).iterate (step_maps D m) n
  apply le_of_tendsto_of_tendsto (tendsto_const_nhds (x := s) (f := 𝓝[>] (0:ℝ)))
    ((c 0 (by simp)).tendsto.mono_left (le_inf nhdsWithin_le_nhds
      (le_principal_iff.mpr (Icc_mem_nhdsGT (by norm_num : (0:ℝ) < 1)))))
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1)] with e he
  have l := tree.line D hm (schedule D hm ⟨he.1,he.2.le⟩) x y
  rw [fx,gy,xy.cross,xy.left,xy.right,Complex.ofReal_re] at l
  norm_num at l
  linarith

end Quantum.General
