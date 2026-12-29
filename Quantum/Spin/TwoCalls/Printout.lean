import Quantum.Spin.Detector.SpinGates

/-! # The joint law of the classical printout -/

noncomputable section
open Real Set Finset
open scoped InnerProductSpace
namespace Quantum.Spin.Written

def select (j : Bool) (u : Bit) := if j then (Xbasis u).fst else (Xbasis u).snd

def first (x : ℝ) : ℂ := amp (1/2) (↑(√x):ℂ)
def second (j : Bool) (x : ℝ) := sgn j (first x)

lemma selected (p m : ℝ) (j : Bool) : select j (front p) = first p ∧ select j (back m) = second j m := by
  cases j <;> simp [select,front,back,Xbasis,first,second,sgn,amp,both]

lemma first_sq {x : ℝ} (hx : 0 ≤ x) : ‖first x‖^2=x/2 := by
  rw [first,amp_sq (by norm_num)]
  simp [sq_abs,Real.sq_sqrt hx,inv_mul_eq_div]

lemma second_sq {x : ℝ} (j : Bool) (hx : 0 ≤ x) : ‖second j x‖^2=x/2 := by
  cases j <;> simp [second,sgn,first_sq hx]

def leftX (P : Point) := both (amp (1/2) (first P.c)) (first P.a)
def leftY (P : Point) (j : Bool) := both (amp (1/2) (second j P.u)) (second j P.w)
def rightX (P : Point) (j : Bool) := both (first P.b) (amp (1/2) (second j P.u))
def rightY (P : Point) (j : Bool) := both (second j P.v) (amp (1/2) (first P.c))

lemma real_pair (P : Point) (j : Bool) :
    ⟪leftX P,leftY P j⟫_ℂ = ⟪leftY P j,leftX P⟫_ℂ ∧
    ⟪rightX P j,rightY P j⟫_ℂ = ⟪rightY P j,rightX P j⟫_ℂ := by
  simp only [leftX,leftY,rightX,rightY,both_inner]
  cases j <;> simp [first,second,sgn,amp,RCLike.inner_apply] <;> constructor <;> ring

lemma gain_half (p m : ℝ) : gain (p/2) (m/2) = gain p m / 2 := by
  unfold gain
  rw [show p/2*(m/2) = (p*m)/4 by ring,Real.sqrt_div' _ (by norm_num),
    show √(4:ℝ) = 2 by norm_num]
  ring

def score (P : Point) (j : Bool) (L R : Bit →ₗᵢ[ℂ] Double Bit) :=
  bias L (leftX P) (leftY P j) + bias R (rightX P j) (rightY P j)

lemma conditional (P : Point) (ok : P.ok) (j : Bool) :
    ∃ L R, score P j L R = finish P/2 := by
  obtain ⟨hc,hb,ha,hu,hv,hw,_⟩ := ok
  obtain ⟨L,l⟩ := read_real _ _ (real_pair P j).1
  obtain ⟨R,r⟩ := read_real _ _ (real_pair P j).2
  refine ⟨L,R,?_⟩
  rw [score,l,r,leftX,leftY,rightX,rightY,both_norm,both_norm,both_norm,both_norm]
  simp only [amp_sq (by norm_num : (0:ℝ) ≤ 1/2),first_sq hc,first_sq ha,first_sq hb,
    second_sq j hu,second_sq j hw,second_sq j hv]
  rw [show (1:ℝ)/2*(P.c/2)+P.a/2 = (P.c/2+P.a)/2 by ring,
      show (1:ℝ)/2*(P.u/2)+P.w/2 = (P.u/2+P.w)/2 by ring,
      show P.b/2+1/2*(P.u/2) = (P.b+P.u/2)/2 by ring,
      show P.v/2+1/2*(P.c/2) = (P.v+P.c/2)/2 by ring,gain_half,gain_half,finish]
  ring

theorem simultaneous (P : Point) (h : P.ok) :
    ∃ (T : Prep Bit Bit) (L R : Bool → Bit →ₗᵢ[ℂ] Double Bit),
    let x := front (1-P.z)
    let y := back (P.z/2)
    bias Xbasis (T.c x) (T.c y)+bias Xbasis (T.b x) (T.b y)+bias Xbasis (T.a x) (T.a y) = P.early ∧
    (∀ j, both (amp (1/2) (select j (T.c x))) (select j (T.a x)) = leftX P ∧
      both (amp (1/2) (select j (T.c y))) (select j (T.a y)) = leftY P j ∧
      both (select j (T.b x)) (amp (1/2) (select j (T.c y))) = rightX P j ∧
      both (select j (T.b y)) (amp (1/2) (select j (T.c x))) = rightY P j) ∧
    (∑ j, score P j (L j) (R j)) = finish P := by
  obtain ⟨T,c,b,a,u,v,w⟩ := make_tag h
  choose L R eq using conditional P h
  obtain ⟨hc,hb,ha,hu,hv,hw,_⟩ := h
  refine ⟨T,L,R,?_,?_,?_⟩
  · rw [c,b,a,u,v,w,Xgain hc hu,Xgain hb hv,Xgain ha hw];rfl
  · intro j
    rw [c,b,a,u,v,w,(selected P.c P.u j).1,(selected P.c P.u j).2,
      (selected P.b P.v j).1,(selected P.b P.v j).2,(selected P.a P.w j).1,(selected P.a P.w j).2]
    exact ⟨rfl,rfl,rfl,rfl⟩
  · rw [Fintype.sum_bool,eq,eq];ring

end Quantum.Spin.Written
