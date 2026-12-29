import Quantum.Adaptive.Height.Start
import Quantum.Adaptive.Rates.CrossoverIteration

noncomputable section
open Finset Set
open scoped InnerProductSpace ComplexConjugate
namespace Quantum.Height
variable {E F I J : Type} [Fintype I] [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

def mix (s : ℝ) (u : I → E) (v : J → E) : I ⊕ J → E :=
  Sum.elim (fun i => (↑(Real.sqrt s):ℂ) • u i) (fun i => (↑(Real.sqrt (1-s)):ℂ) • v i)

lemma mix_dot {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (u v : I → E) (x y : J → E) :
    dot (mix s u x) (mix s v y) = (s:ℂ)*dot u v + (↑(1-s:ℝ):ℂ)*dot x y := by
  simp only [dot_sum,mix,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,inner_smul_left,
    inner_smul_right,Complex.conj_ofReal,← mul_assoc,← sq,← Complex.ofReal_pow,
    Real.sq_sqrt hs.1,Real.sq_sqrt (sub_nonneg.mpr hs.2),← mul_sum]

lemma mix_mass {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (u : I → E) (x : J → E) :
    mass (mix s u x) = s*mass u + (1-s)*mass x := by
  simp [mass,mix,Fintype.sum_sum_type,norm_smul,mul_pow,sq_abs,Real.sq_sqrt hs.1,
    Real.sq_sqrt (sub_nonneg.mpr hs.2),mul_sum]

omit [Fintype I] [Fintype J] in
lemma image_mix (s : ℝ) (u : I → E) (x : J → E) (a : E →ₗ[ℂ] F) :
    a ∘ mix s u x = mix s (a ∘ u) (a ∘ x) := by
  funext i; cases i <;> simp [mix]

def padPair (x y : I → E) (b : Bool) : I ⊕ I ⊕ I → E :=
  Sum.elim (if b then x else y) (Sum.elim (if b then y else 0) (if b then 0 else x))

omit [InnerProductSpace ℂ E] in
lemma pad_mass (x y : I → E) (b : Bool) : mass (padPair x y b) = mass x + mass y := by
  cases b <;> simp [padPair,mass,Fintype.sum_sum_type,add_comm]

omit [Fintype I] in
lemma pad_img (x y : I → E) (b : Bool) (a : E →ₗ[ℂ] F) :
    a ∘ padPair x y b = padPair (a ∘ x) (a ∘ y) b := by
  funext i
  rcases i with i | (i | i) <;> cases b <;> simp [padPair]

lemma pad_dot (x y u v : I → E) : dot (padPair x y true) (padPair u v false) = dot x v := by
  simp [dot_sum,padPair,Fintype.sum_sum_type]

lemma homogeneous {A B : Space E F} {δ : ℝ} (x y : I → E) :
    feasible A B δ x y ↔ ∀ a ∈ A, ∀ b ∈ B,
      2*(dot (a ∘ x) (b ∘ y)).re ≤ (1-δ)*(mass (a ∘ x)+mass (b ∘ y)) := by
  unfold feasible
  simp_rw [vec_diff]
  constructor <;> intro h a ha b hb <;> unfold dot at * <;> linarith only [h a ha b hb]

lemma gain_le_one {A B : Space E F} {s : ℝ} (e : (deficits A B (1-s)).Nonempty) : gain A B s ≤ 1 :=
  sub_le_self _ (le_csInf e (deficits_nn A B _))

lemma gain_bound {A B : Space E F} {s : ℝ} {x y : I → E} (p : 0 < mass x)
    (e : mass x = mass y) (h : feasible A B (1-s) x y) :
    (dot x y).re ≤ gain A B s * mass x := by
  let v := 1-(dot x y).re/mass x
  have hv : v ∈ deficits A B (1-s) := by
    refine ⟨I,inferInstance,x,y,p,e,h,?_⟩
    rw [vec_diff,← e]
    unfold v dot
    field_simp
    ring
  have z := csInf_le (show BddBelow (deficits A B (1-s)) from ⟨0,deficits_nn _ _ _⟩) hv
  rw [← div_le_iff₀ p]
  unfold gain v at *
  linarith

theorem progress_pair {A B : Space E F} {x y : I → E} (e : dot x y = 1)
    (z : ∀ a ∈ A, ∀ b ∈ B, dot (a ∘ x) (b ∘ y) = 0) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    s*(mass x+mass y) + (1-s) ≤ gain A B s * (mass x+mass y) := by
  let u := padPair x y true
  let v := padPair x y false
  have q : 0 < mass x + mass y := by
    have w := mass_nn (x-y)
    rw [vec_diff,show ⟪vec x,vec y⟫_ℂ = 1 from e,Complex.one_re] at w
    linarith
  have mx : mass (mix s u u) = mass x+mass y := by rw [mix_mass hs,pad_mass];ring
  have my : mass (mix s u v) = mass x+mass y := by rw [mix_mass hs,pad_mass,pad_mass];ring
  have f : feasible A B (1-s) (mix s u u) (mix s u v) := by
    apply (homogeneous _ _).mpr
    intro a ha b hb
    rw [image_mix,image_mix,mix_dot hs,mix_mass hs,mix_mass hs,sub_sub_cancel]
    have t := mass_nn (a ∘ u-b ∘ u)
    rw [vec_diff] at t
    have c : dot (a ∘ u) (b ∘ v) = 0 := by
      rw [pad_img,pad_img,pad_dot,z a ha b hb]
    have j : mass (b ∘ v) = mass (b ∘ u) := by rw [pad_img,pad_img,pad_mass,pad_mass]
    rw [c,j,mul_zero,add_zero,Complex.re_ofReal_mul]
    unfold dot
    linarith only [mul_nonneg hs.1 t]
  have g := gain_bound (mx.symm ▸ q) (mx.trans my.symm) f
  have a : (dot u u).re = mass x+mass y := by
    rw [dot,inner_self_eq_norm_sq_to_K]
    change ((‖vec u‖:ℂ)^2).re = _
    rw [← Complex.ofReal_pow,Complex.ofReal_re,vec_mass,pad_mass]
  rw [mx,mix_dot hs,pad_dot,e,mul_one,Complex.add_re,Complex.re_ofReal_mul,a,Complex.ofReal_re] at g
  exact g

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]

theorem progress {A B : Space E F} (h : LinearMap.id ∉ crossSpan A B) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ s ∈ Icc (0:ℝ) 1, s+κ*(1-s) ≤ gain A B s := by
  obtain ⟨x,y,e,z⟩ := orthogonal_seed h
  have q : 0 < mass x + mass y := by
    have w := mass_nn (x-y)
    rw [vec_diff,show ⟪vec x,vec y⟫_ℂ = 1 from e,Complex.one_re] at w
    linarith
  refine ⟨1/(mass x+mass y),by positivity,fun s hs => ?_⟩
  apply le_of_mul_le_mul_right _ q
  rw [add_mul,mul_right_comm (1/_),one_div_mul_cancel q.ne',one_mul]
  exact progress_pair e z hs

theorem realized_zero {A B : Space E F} (h : LinearMap.id ∉ crossSpan A B)
    (s : ℝ) (p : 0 ≤ s) : 1 ∈ deficits A B (1-s) := by
  obtain ⟨x,y,e,_⟩ := orthogonal_seed h
  let u := Sum.elim x (0 : Fin (Module.finrank ℂ E) → E)
  let v := Sum.elim (0 : Fin (Module.finrank ℂ E) → E) x
  have q : 0 < mass x := by
    rw [← vec_mass,sq_pos_iff,norm_ne_zero_iff]
    intro a
    simp [dot,a] at e
  have mx : mass u = mass x := by simp [mass,u,Fintype.sum_sum_type]
  have my : mass v = mass x := by simp [mass,v,Fintype.sum_sum_type]
  refine ⟨_,inferInstance,u,v,mx.symm ▸ q,mx.trans my.symm,(homogeneous _ _).mpr ?_,?_⟩
  · intro a _ b _
    have r : dot (a ∘ u) (b ∘ v) = 0 := by simp [dot_sum,u,v,Fintype.sum_sum_type]
    rw [r,Complex.zero_re,mul_zero,sub_sub_cancel]
    exact mul_nonneg p (add_nonneg (mass_nn _) (mass_nn _))
  · rw [vec_diff,mx,my]
    have d : dot u v = 0 := by simp [dot_sum,u,v,Fintype.sum_sum_type]
    change _ + _ - 2*(dot u v).re = _
    rw [d,Complex.zero_re];ring

theorem drift {A B : Space E F} {d : ℕ} (h : HasHeight A B (d+1))
    (hd : 1 < d+1) (e : LinearMap.id ∉ crossSpan A B) :
    ∃ C κ : ℝ, Adaptive.Drift (gain A B) (d+1) C κ := by
  obtain ⟨κ,q,k⟩ := progress e
  obtain ⟨M,p,l⟩ := height_lower (A := A) (B := B) (d := d) h.1
  obtain ⟨_,b,_,b0,u⟩ := height_power h
  let C := 1+2*M+b+2^(d+1)
  have cp : 0 < C := by unfold C; positivity
  refine ⟨C,κ,hd,by unfold C; linarith [show (0:ℝ) < 2^(d+1) by positivity],q,
    fun s hs => k s ⟨hs.1,hs.2.le⟩,fun s hs => ?_⟩
  have m := realized_zero e s hs.1
  have r : 0 < 1-s := sub_pos.mpr hs.2
  constructor
  · rw [gain,sub_sub_cancel]
    apply le_csInf ⟨1,m⟩
    rintro v ⟨K,f,x,y,xp,_,z,w⟩
    have a := l K x y (1-s) ⟨r.le,by linarith [hs.1]⟩ z
    rw [w] at a
    have nn : 0 ≤ v := le_of_mul_le_mul_right (by linarith [mass_nn (x-y)]) xp
    have lc : 2*M ≤ C := by unfold C;linarith [show (0:ℝ) < 2^(d+1) by positivity]
    rw [div_le_iff₀ cp]
    refine le_trans (b := v*(2*M)) ?_ (mul_le_mul_of_nonneg_left lc nn)
    exact le_of_mul_le_mul_right (by linarith only [a]) xp
  · by_cases small : 1-s ≤ 1/2
    · have ub := (u (1-s) ⟨r.le,small⟩).2
      rw [sub_sub_cancel,mul_comm b] at ub
      exact ub.trans (mul_le_mul_of_nonneg_left (by unfold C;linarith [show (0:ℝ) < 2^(d+1) by positivity])
        (by positivity))
    · have lo := k s ⟨hs.1,hs.2.le⟩
      have a : 1-gain A B s ≤ 1 := by linarith [mul_pos q r,hs.1]
      refine a.trans ?_
      have z : 1 ≤ (2*(1-s))^(d+1) := one_le_pow₀ (by linarith)
      rw [mul_pow,mul_comm] at z
      exact z.trans (mul_le_mul_of_nonneg_left (by unfold C;linarith) (by positivity))

end Quantum.Height
