import Quantum.Examples.Qutrit.Qutrit
import Quantum.Foundations.Gram

noncomputable section
open Set Real
open scoped InnerProductSpace
namespace Quantum.Qutrit

structure Probe (E : Type) where
  x : E
  y : E
  z : E

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def mass (u : Probe E) : ℝ := ‖u.x‖^2+‖u.y‖^2+‖u.z‖^2
def score (u v : Probe E) : ℝ := (⟪u.x,v.x⟫_ℂ).re+(⟪u.y,v.y⟫_ℂ).re+(⟪u.z,v.z⟫_ℂ).re
def half (x : E) : E := (↑(√(1/2:ℝ)):ℂ) • x
def A (u : Probe E) := both (both u.z 0) (both (half u.x) 0)
def plus (u : Probe E) := both (both u.y 0) (both 0 (half u.x))
def minus (u : Probe E) := both (both u.y 0) (both 0 (-half u.x))

def feasible (s : ℝ) (u v : Probe E) : Prop := mass u = 1 ∧ mass v = 1 ∧
  Angle s (LinearMap.range (combine (A u) (plus u)))
    (LinearMap.range (combine (A v) (minus v)))

lemma half_sq (x : E) : ‖half x‖^2 = ‖x‖^2/2 := by
  simp [half,norm_smul,mul_pow,sq_abs,Real.sq_sqrt]
  ring

lemma half_dot (x y : E) : ⟪half x,half y⟫_ℂ = ⟪x,y⟫_ℂ/2 := by
  have h : (↑(√(1/2:ℝ)):ℂ)^2 = 1/2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [half,half,inner_smul_left,inner_smul_right,Complex.conj_ofReal,← mul_assoc,← pow_two,h]
  ring

lemma A_sq (u : Probe E) : ‖A u‖^2 = ‖u.x‖^2/2+‖u.z‖^2 := by simp [A,half_sq,add_comm]
lemma plus_sq (u : Probe E) : ‖plus u‖^2 = ‖u.x‖^2/2+‖u.y‖^2 := by simp [plus,half_sq,add_comm]
lemma minus_sq (u : Probe E) : ‖minus u‖^2 = ‖u.x‖^2/2+‖u.y‖^2 := by simp [minus,half_sq,add_comm]

theorem channels (u : Probe E) :
    ‖A u‖^2 + ‖plus u‖^2 = mass u ∧ ‖A u‖^2 + ‖minus u‖^2 = mass u := by
  rw [A_sq,plus_sq,minus_sq,mass]
  constructor <;> ring

lemma A_dot (u v : Probe E) : ⟪A u,A v⟫_ℂ = ⟪u.x,v.x⟫_ℂ/2 + ⟪u.z,v.z⟫_ℂ := by
  simp only [A,both_inner,half_dot,inner_zero_left,add_zero,zero_add,add_comm]

lemma B_dot (u v : Probe E) : ⟪plus u,minus v⟫_ℂ = -⟪u.x,v.x⟫_ℂ/2 + ⟪u.y,v.y⟫_ℂ := by
  simp only [plus,minus,both_inner,half_dot,inner_zero_left,inner_neg_right,add_zero,zero_add,
    neg_div,add_comm]

def avg (u v : E) := (‖u‖^2+‖v‖^2)/2

lemma re_bound {s : ℝ} (hs : 0 ≤ s) {x y : E}
    (h : ‖⟪x,y⟫_ℂ‖ ≤ s*‖x‖*‖y‖) : |(⟪x,y⟫_ℂ).re| ≤ s * avg x y := by
  apply (Complex.abs_re_le_norm _).trans (h.trans _)
  unfold avg
  linarith [mul_nonneg hs (sq_nonneg (‖x‖-‖y‖))]

lemma coord (x y : E) : |(⟪x,y⟫_ℂ).re| ≤ avg x y := by
  simpa using re_bound (by norm_num : (0:ℝ) ≤ 1)
    (show ‖⟪x,y⟫_ℂ‖ ≤ 1*‖x‖*‖y‖ by simpa using norm_inner_le_norm (𝕜 := ℂ) x y)

lemma necessary {s : ℝ} (hs : 0 ≤ s) {u v : Probe E} (h : feasible s u v) :
    LP s (avg u.x v.x) (avg u.y v.y) (avg u.z v.z)
      (⟪u.x,v.x⟫_ℂ).re (⟪u.y,v.y⟫_ℂ).re (⟪u.z,v.z⟫_ℂ).re := by
  obtain ⟨f,g,l⟩ := h
  refine ⟨?_,coord _ _,coord _ _,coord _ _,?_,?_⟩
  · unfold avg
    unfold mass at f g
    linarith
  · have j := re_bound hs (l (A u) ⟨(1,0),by simp [combine]⟩ (A v) ⟨(1,0),by simp [combine]⟩)
    rw [A_dot,avg,A_sq,A_sq] at j
    simp at j
    unfold avg
    convert j using 1
    congr 1
    ring
  · have j := re_bound hs (l (plus u) ⟨(0,1),by simp [combine]⟩ (minus v) ⟨(0,1),by simp [combine]⟩)
    rw [B_dot,avg,plus_sq,minus_sq] at j
    simp at j
    unfold avg
    convert j using 1
    congr 1
    ring

lemma ortho_norm {a b : E} (h : ⟪a,b⟫_ℂ = 0) (p : ℂ × ℂ) :
    ‖combine a b p‖^2 = (‖p.1‖*‖a‖)^2+(‖p.2‖*‖b‖)^2 := by
  change ‖p.1 • a + p.2 • b‖^2 = _
  rw [@norm_add_sq ℂ,inner_smul_left,inner_smul_right,h,norm_smul,norm_smul]
  simp

theorem ortho_angle {s : ℝ} (hs : 0 ≤ s) {a b c d : E}
    (f : ⟪a,b⟫_ℂ = 0) (g : ⟪c,d⟫_ℂ = 0) (i : ⟪a,d⟫_ℂ = 0) (j : ⟪b,c⟫_ℂ = 0)
    (ac : ‖⟪a,c⟫_ℂ‖ ≤ s*‖a‖*‖c‖) (bd : ‖⟪b,d⟫_ℂ‖ ≤ s*‖b‖*‖d‖) :
    Angle s (LinearMap.range (combine a b)) (LinearMap.range (combine c d)) := by
  rintro _ ⟨p,rfl⟩ _ ⟨q,rfl⟩
  have cs : ‖p.1‖*‖a‖*(‖q.1‖*‖c‖)+‖p.2‖*‖b‖*(‖q.2‖*‖d‖) ≤
      ‖combine a b p‖ * ‖combine c d q‖ := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,ortho_norm f,ortho_norm g]
    linarith only [sq_nonneg (‖p.1‖*‖a‖*(‖q.2‖*‖d‖)-‖p.2‖*‖b‖*(‖q.1‖*‖c‖))]
  have hi : ⟪combine a b p,combine c d q⟫_ℂ =
      (star p.1)*(q.1*⟪a,c⟫_ℂ) + (star p.2)*(q.2*⟪b,d⟫_ℂ) := by
    change ⟪p.1 • a + p.2 • b,q.1 • c + q.2 • d⟫_ℂ = _
    simp [inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,i,j]
    ring
  rw [hi]
  apply (norm_add_le _ _).trans
  simp only [norm_mul,norm_star]
  linarith only [mul_le_mul_of_nonneg_left cs hs,
    mul_le_mul_of_nonneg_left ac (by positivity : 0 ≤ ‖p.1‖*‖q.1‖),
    mul_le_mul_of_nonneg_left bd (by positivity : 0 ≤ ‖p.2‖*‖q.2‖)]

lemma pair {p x : ℝ} (h : |x| ≤ p) : ∃ a b : Double ℂ,
    ‖a‖^2 = p ∧ ‖b‖^2 = p ∧ ⟪a,b⟫_ℂ = (x:ℂ) := by
  obtain ⟨l,u⟩ := abs_le.mp h
  let r := √((p+x)/2)
  let t := √((p-x)/2)
  have e : r^2 = (p+x)/2 := Real.sq_sqrt (by linarith)
  have f : t^2 = (p-x)/2 := Real.sq_sqrt (by linarith)
  refine ⟨both (r:ℂ) (t:ℂ),both (r:ℂ) (-(t:ℂ)),?_,?_,?_⟩
  · simp [sq_abs,e,f]; ring
  · simp [sq_abs,e,f]; ring
  · have i : r*r+ -t*t = x := by linarith
    rw [both_inner,RCLike.inner_apply,RCLike.inner_apply,Complex.conj_ofReal,Complex.conj_ofReal]
    exact_mod_cast i

lemma matching {s p x : ℝ} {a b : E} (f : ‖a‖^2 = p) (g : ‖b‖^2 = p)
    (e : ⟪a,b⟫_ℂ = (x:ℂ)) (l : |x| ≤ s*p) : ‖⟪a,b⟫_ℂ‖ ≤ s*‖a‖*‖b‖ := by
  have r := (sq_eq_sq₀ (norm_nonneg a) (norm_nonneg b)).mp (f.trans g.symm)
  rw [e,Complex.norm_real,Real.norm_eq_abs,r,mul_assoc,← pow_two,g]
  exact l

abbrev Ref := Double (Double ℂ)

lemma sufficient {s p₀ p₁ p₂ x₀ x₁ x₂ : ℝ} (hs : 0 ≤ s) (h : LP s p₀ p₁ p₂ x₀ x₁ x₂) :
    ∃ u v : Probe Ref, feasible s u v ∧ score u v = x₀+x₁+x₂ := by
  obtain ⟨a,b,ha,hb,ab⟩ := pair h.zero
  obtain ⟨c,d,hc,hd,cd⟩ := pair h.one
  obtain ⟨e,f,he,hf,ef⟩ := pair h.two
  let u : Probe Ref := ⟨both a 0,both c 0,both 0 e⟩
  let v : Probe Ref := ⟨both b 0,both d 0,both 0 f⟩
  have x : ⟪u.x,v.x⟫_ℂ = (x₀:ℂ) := by rw [show u.x = both a 0 from rfl,
    show v.x = both b 0 from rfl, both_inner,ab,inner_zero_left,add_zero]
  have y : ⟪u.y,v.y⟫_ℂ = (x₁:ℂ) := by rw [show u.y = both c 0 from rfl,
    show v.y = both d 0 from rfl, both_inner,cd,inner_zero_left,add_zero]
  have z : ⟪u.z,v.z⟫_ℂ = (x₂:ℂ) := by rw [show u.z = both 0 e from rfl,
    show v.z = both 0 f from rfl, both_inner,ef,inner_zero_left,zero_add]
  refine ⟨u,v,⟨?_,?_,ortho_angle hs ?_ ?_ ?_ ?_ ?_ ?_⟩,?_⟩
  · simp [mass,u,ha,hc,he,h.mass]
  · simp [mass,v,hb,hd,hf,h.mass]
  · simp only [A,plus,u,both_inner,inner_zero_left,inner_zero_right,zero_add]
  · simp only [A,minus,v,both_inner,inner_zero_left,inner_zero_right,zero_add]
  · simp only [A,minus,u,v,both_inner,inner_zero_left,inner_zero_right,zero_add]
  · simp only [plus,A,u,v,both_inner,inner_zero_left,inner_zero_right,zero_add]
  · apply matching _ _ _ h.first
    · rw [A_sq]; simp [u,ha,he]
    · rw [A_sq]; simp [v,hb,hf]
    · rw [A_dot,x,z]; push_cast; rfl
  · apply matching _ _ _ h.second
    · rw [plus_sq]; simp [u,ha,hc]
    · rw [minus_sq]; simp [v,hb,hd]
    · rw [B_dot,x,y]; push_cast; rfl
  · rw [score,x,y,z,Complex.ofReal_re,Complex.ofReal_re,Complex.ofReal_re]

def attained (s : ℝ) : Set ℝ := {r | ∃ (H : Type) (_ : NormedAddCommGroup H)
    (_ : InnerProductSpace ℂ H) (_ : FiniteDimensional ℂ H) (u v : Probe H),
    feasible s u v ∧ score u v = r}

theorem reduction {s : ℝ} (hs : 0 ≤ s) : attained s = values s := by
  ext r
  constructor
  · rintro ⟨H,h₁,h₂,h₃,u,v,h,rfl⟩
    exact ⟨_,_,_,_,_,_,necessary hs h,rfl⟩
  · rintro ⟨_,_,_,_,_,_,h,rfl⟩
    obtain ⟨u,v,hf,e⟩ := sufficient hs h
    exact ⟨Ref,inferInstance,inferInstance,inferInstance,u,v,hf,e⟩

theorem optimum {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : IsGreatest (attained s) (gain s) := by
  rw [reduction hs.1]
  exact lp_optimum hs

end Quantum.Qutrit
