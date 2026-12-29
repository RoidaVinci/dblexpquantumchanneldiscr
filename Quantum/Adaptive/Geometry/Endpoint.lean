import Quantum.Adaptive.Geometry.EndpointProbe

noncomputable section
open Set Filter Topology
namespace Quantum.Height

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] {A B : Space E F}

/-- An optimal pair at level `s` can be made feasible at zero without losing
input overlap. The additional mass is bounded linearly in `s`. -/
theorem gain_endpoint (e : LinearMap.id ∉ crossSpan A B) :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Icc (0:ℝ) 1, gain A B s - gain A B 0 ≤ C*s := by
  obtain ⟨C,c,correct⟩ := correction e
  refine ⟨1+C/2,by positivity,fun s hs => ?_⟩
  rcases hs.1.eq_or_lt with rfl | p
  · simp
  obtain ⟨x,y,mx,my,f,opt⟩ := optimal_pair e p.le
  obtain ⟨K,_,u,v,h,d,z⟩ := correct s p _ _ x y mx my f
  have orth : feasible A B (1-0) (join s u x) (join s v y) := by
    apply (homogeneous _ _).mpr
    intro a ha b hb
    have q : (LinearMap.adjoint a).comp b ∈ crossSpan A B :=
      Submodule.subset_span ⟨(⟨a,ha⟩,⟨b,hb⟩),rfl⟩
    rw [← decision_cross,decision_join p.le,z _ q]
    simp
  have a := gain_unit e (show (0:ℝ) ∈ Icc 0 1 by simp)
  have b := balanced_bound a.1 orth
  rw [← decision_id,decision_join p.le,d,mul_zero,zero_add,decision_id,opt,Complex.ofReal_re,
    mass_join p.le,mass_join p.le,mx,my] at b
  have k := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h p.le) a.1
  have t := mul_le_mul_of_nonneg_right a.2 (mul_nonneg p.le c)
  linarith only [b,k,t,p]

theorem gain_cont_zero (e : LinearMap.id ∉ crossSpan A B) :
    ContinuousWithinAt (gain A B) (Icc (0:ℝ) 1) 0 := by
  obtain ⟨C,c,a⟩ := gain_endpoint e
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  refine ⟨ε/C,div_pos hε c,fun s hs h => ?_⟩
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hs.1,lt_div_iff₀ c] at h
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (gain_mono e (by simp) hs.1 hs.1))]
  exact (a s hs).trans_lt (by rwa [mul_comm])

end Quantum.Height
