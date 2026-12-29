import Quantum.Adaptive.Geometry.Compact

noncomputable section
open Finset Set Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace Quantum.Height
variable {E F I : Type} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

lemma feasible_mono {A B : Space E F} {x y : I → E} {δ ε : ℝ} (p : ε ≤ δ)
    (h : feasible A B δ x y) : feasible A B ε x y := fun a ha b hb =>
  (mul_le_mul_of_nonneg_right p (add_nonneg (mass_nn _) (mass_nn _))).trans (h a ha b hb)

lemma scaled_dot (x y : I → E) (c d : ℂ) :
    dot (c • x) (d • y) = conj c * d * dot x y := by
  change ⟪c • vec x,d • vec y⟫_ℂ = _
  rw [inner_smul_left,inner_smul_right,mul_assoc];rfl

lemma abs_bound {A B : Space E F} {s : ℝ} {x y : I → E} (h : feasible A B (1-s) x y)
    (a : mass x = 1) (b : mass y = 1) : ‖dot x y‖ ≤ gain A B s := by
  by_cases z : dot x y = 0
  · simpa only [a,mul_one,z,Complex.zero_re,norm_zero] using
      gain_bound (show 0 < mass x by rw [a];norm_num) (a.trans b.symm) h
  let c := conj (dot x y) / (‖dot x y‖:ℂ)
  have n : ‖c‖ = 1 := by simp [c,z]
  have w : c*dot x y = (‖dot x y‖:ℂ) := by
    unfold c
    rw [div_mul_eq_mul_div,Complex.conj_mul']
    field_simp
  have e : mass (c • y) = 1 := by rw [scale_mass,n,b];norm_num
  have f := feasible_scale h 1 c
  rw [one_smul] at f
  have l := gain_bound (show 0 < mass x by rw [a];norm_num) (a.trans e.symm) f
  have d : dot x (c • y) = (‖dot x y‖:ℂ) := by
    simpa using (scaled_dot x y 1 c).trans (by simpa using w)
  simpa only [d,a,mul_one,Complex.ofReal_re] using l

lemma balanced_bound {A B : Space E F} {s : ℝ} (q : 0 ≤ gain A B s) {x y : I → E}
    (h : feasible A B (1-s) x y) : 2*(dot x y).re ≤ gain A B s * (mass x+mass y) := by
  rw [← vec_mass,← vec_mass]
  by_cases z : vec x = 0
  · simp only [dot,z,inner_zero_left,Complex.zero_re,mul_zero]; positivity
  by_cases w : vec y = 0
  · simp only [dot,w,inner_zero_right,Complex.zero_re,mul_zero]; positivity
  have u := norm_pos_iff.mpr z
  have v := norm_pos_iff.mpr w
  let a : ℂ := ↑‖vec y‖
  let b : ℂ := ↑‖vec x‖
  have e : mass (a • x) = ‖vec y‖^2*‖vec x‖^2 := by
    rw [scale_mass,Complex.norm_real,Real.norm_eq_abs,sq_abs,vec_mass,vec_mass]
  have f : mass (b • y) = ‖vec y‖^2*‖vec x‖^2 := by
    rw [scale_mass,Complex.norm_real,Real.norm_eq_abs,sq_abs,vec_mass,vec_mass,mul_comm]
  have l := gain_bound (show 0 < mass (a • x) by rw [e]; positivity) (e.trans f.symm) (feasible_scale h a b)
  rw [e,scaled_dot,Complex.conj_ofReal,← Complex.ofReal_mul,Complex.re_ofReal_mul] at l
  apply le_of_mul_le_mul_left _ (mul_pos v u)
  linarith only [l,mul_nonneg (mul_nonneg q (mul_nonneg v.le u.le)) (sq_nonneg (‖vec x‖-‖vec y‖))]

def dilute (r : ℝ) (x : I → E) (b : Bool) :=
  mix r x (if b then Sum.elim x (0 : I → E) else Sum.elim (0 : I → E) x)

lemma dilute_norm {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (x : I → E) (b : Bool) :
    mass (dilute r x b) = mass x := by
  rw [dilute,mix_mass hr]
  cases b <;> simp [mass,Fintype.sum_sum_type] <;> ring

lemma dilute_dot {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (x y : I → E) :
    dot (dilute r x true) (dilute r y false) = (r:ℂ)*dot x y := by
  rw [dilute,dilute,mix_dot hr]
  simp [dot_sum,Fintype.sum_sum_type]

omit [Fintype I] in
lemma dilute_image (r : ℝ) (x : I → E) (b : Bool) (a : E →ₗ[ℂ] F) :
    a ∘ dilute r x b = dilute r (a ∘ x) b := by
  rw [dilute,image_mix,dilute]
  congr 1
  funext i
  cases i <;> cases b <;> simp

lemma dilute_feasible {A B : Space E F} {s r : ℝ} {x y : I → E} (hr : r ∈ Icc (0:ℝ) 1)
    (h : feasible A B (1-s) x y) :
    feasible A B (1-r*s) (dilute r x true) (dilute r y false) := by
  rw [homogeneous] at h ⊢
  intro a ha b hb
  rw [dilute_image,dilute_image,dilute_norm hr,dilute_norm hr,dilute_dot hr,Complex.re_ofReal_mul]
  linarith only [mul_le_mul_of_nonneg_left (h a ha b hb) hr.1]

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] {A B : Space E F}

theorem optimal_pair (e : LinearMap.id ∉ crossSpan A B) {s : ℝ} (hs : 0 ≤ s) :
    ∃ u v : Size E → E, mass u = 1 ∧ mass v = 1 ∧ feasible A B (1-s) u v ∧
      dot u v = (gain A B s : ℂ) := by
  obtain ⟨u,v,a,b,f,w⟩ := attained ⟨_,realized_zero e s hs⟩
  have r := abs_bound f a b
  have eq := Complex.sq_norm (dot u v)
  rw [Complex.normSq_apply,w] at eq
  have i : (dot u v).im = 0 := by nlinarith [pow_le_pow_left₀ (norm_nonneg _) r 2]
  exact ⟨u,v,a,b,f,Complex.ext w i⟩

theorem gain_mono (e : LinearMap.id ∉ crossSpan A B) : MonotoneOn (gain A B) (Ici 0) := by
  intro s hs t _ h
  obtain ⟨x,y,a,b,f,w⟩ := optimal_pair e hs
  have k := gain_bound (show 0 < mass x by rw [a];norm_num) (a.trans b.symm)
    (feasible_mono (sub_le_sub_left h 1) f)
  simpa only [w,a,mul_one,Complex.ofReal_re] using k

theorem cross_scale (e : LinearMap.id ∉ crossSpan A B) {s r : ℝ} (hs : 0 ≤ s)
    (hr : r ∈ Icc (0:ℝ) 1) : r*gain A B s ≤ gain A B (r*s) := by
  obtain ⟨x,y,a,b,f,w⟩ := optimal_pair e hs
  have k := gain_bound (show 0 < mass (dilute r x true) by rw [dilute_norm hr,a];norm_num)
    (by rw [dilute_norm hr,dilute_norm hr,a,b]) (dilute_feasible hr f)
  simpa only [dilute_norm hr,a,mul_one,dilute_dot hr,w,Complex.re_ofReal_mul,Complex.ofReal_re] using k

end Quantum.Height
