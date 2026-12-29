import Quantum.Adaptive.Height.Repair
import Quantum.Adaptive.Geometry.LogRegular

noncomputable section
open Set
namespace Quantum.Height
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
  {A B : Space E F}

lemma feasible_cost {s : ℝ} (e : LinearMap.id ∉ crossSpan A B) (hs : s ∈ Icc (0:ℝ) 1)
    {I : Type} [Fintype I] {x y : I → E} (f : feasible A B (1-s) x y)
    (a : 1 ≤ mass x) (b : mass x = mass y) : 2*(1-gain A B s) ≤ mass (x-y) := by
  have q := gain_unit e hs
  have u := balanced_bound q.1 f
  rw [vec_diff]
  unfold dot at u
  linarith only [u,mul_nonneg (sub_nonneg.mpr q.2) (sub_nonneg.mpr a),
    congrArg (fun t => (1-gain A B s)*t) b]

set_option maxHeartbeats 750000 in
theorem near_one (e : LinearMap.id ∉ crossSpan A B) {d : ℕ} (h : HasHeight A B (d+1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ s t : ℝ, 3/4 ≤ s → s ≤ t → t < 1 → 1-s ≤ 2*(1-t) →
      gain A B t - gain A B s ≤ C*(t-s)*(1-t)^d := by
  obtain ⟨_,M,_,p,b⟩ := height_power h
  obtain ⟨C,c,w⟩ := full_signal A B h.1 (show 0 < 2*M by positivity)
  obtain ⟨R,r,z⟩ := reserve A B d
  refine ⟨C*R*2^d/2,by positivity,fun s t hs st ht close => ?_⟩
  have a : 0 < 1-s := by linarith
  have u : 0 < 1-t := by linarith
  have v : 1-t ≤ 1-s := by linarith
  obtain ⟨x,y,hx,hy,f,xy⟩ := optimal_pair e (by linarith : 0 ≤ t)
  have m : mass (x-y) = 2*(1-gain A B t) := by
    unfold dot at xy
    rw [vec_diff,hx,hy,xy]
    simp;ring
  have l : mass (x-y) ≤ 2*M*(1-t)^(d+1) := by
    have g := (b (1-t) ⟨u.le,by linarith⟩).2
    rw [sub_sub_cancel] at g
    linarith only [m,g]
  have o := w _ x y (1-t) ⟨u,by linarith⟩ f l
  obtain ⟨J,_,X,Y,k,i,j,hj⟩ := z (1-s) ⟨a,by linarith⟩
  have q := repair a v c f i (fun α hα β hβ => (o α β).trans
    (mul_le_mul_of_nonneg_left ((env_mono A B u.le v α β d).trans (hj α hα β hβ)) c.le))
  let ratio := C*((1-s)-(1-t))/(1-s)
  have nn : 0 ≤ ratio := div_nonneg (mul_nonneg c.le (sub_nonneg.mpr v)) a.le
  have g := feasible_cost e (show s ∈ Icc (0:ℝ) 1 from ⟨by linarith,by linarith⟩) q
    (by rw [mass_join nn,hx];exact le_add_of_nonneg_left (mul_nonneg nn (mass_nn _)))
    (by rw [mass_join nn,mass_join nn,k,hx,hy])
  rw [sub_join,mass_join nn,m] at g
  have j' : ratio * mass (X-Y) ≤ C*R*(t-s)*2^d*(1-t)^d := by
    refine (mul_le_mul_of_nonneg_left j nn).trans ?_
    have eq : ratio*(R*(1-s)^(d+1)) = C*R*(t-s)*(1-s)^d := by
      unfold ratio;rw [pow_succ];field_simp;ring
    rw [eq,mul_assoc (C*R*(t-s)),← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a.le close d)
      (mul_nonneg (mul_nonneg c.le r.le) (sub_nonneg.mpr st))
  linarith only [g,j']

end Quantum.Height
