import Quantum.Spin.Detector.Qutrit

/-! # From a qutrit letter to the two spin outputs -/

/-! ## Signs -/

noncomputable section
open Real Set Finset
namespace Quantum.Spin
variable {H G K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [NormedAddCommGroup K] [InnerProductSpace ℂ K]

def tagProbe (T : Prep H G) : Prep H (Double G) where
  c := injectFirst.toLinearMap.comp T.c
  b := { toFun x := both 0 (T.b x)
         map_add' := by intros; apply WithLp.ofLp_injective 2; simp [both]
         map_smul' := by intros; apply WithLp.ofLp_injective 2; simp [both] }
  a := { toFun x := both 0 (T.a x)
         map_add' := by intros; apply WithLp.ofLp_injective 2; simp [both]
         map_smul' := by intros; apply WithLp.ofLp_injective 2; simp [both] }
  mass x := by simpa using T.mass x

def correct (l j : Bool) (x : Double G) :=
  if l then both x.fst (sgn j x.snd) else both (sgn j x.snd) x.fst

def letter (D : Optics) (T : Prep H G) (p l : Bool) (x : H) :=
  if l then T.A D x else both (T.b x) (sgn p (amp D.t (T.c x)))

def phase (p l : Bool) (v : G) := if l then v else sgn p v

theorem raw_to_letter (D : Optics) (T : Prep H G) (p l j : Bool) (x : H) :
    correct l j (row D (tagProbe T) p l j x) = phase p l (amp (1/2) (letter D T p l x)) := by
  cases p <;> cases l <;> cases j <;> apply WithLp.ofLp_injective 2 <;>
    simp [correct,tagProbe,row,phase,letter,sgn,amp,Prep.A,both,injectFirst]

theorem letter_to_raw (D : Optics) (T : Prep H G) (p l j : Bool) (x : H) :
    amp (1/2) ((letter D T p l x).fst + sgn j (letter D T p l x).snd) =
      (if l then row D T p l j x else sgn p (sgn j (row D T p l j x))) := by
  cases p <;> cases l <;> cases j <;>
    simp [letter,sgn,row,Prep.A,both,amp,smul_add,add_comm]

theorem sign_distribution (D : Optics) (T : Prep H G) (p l j : Bool) (x : H) :
    ‖row D (tagProbe T) p l j x‖^2 = (1/2:ℝ)*‖letter D T p l x‖^2 := by
  have v (u : Double G) : ‖correct l j u‖^2 = ‖u‖^2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2 u]
    cases l <;> cases j <;> simp [correct,sgn,add_comm]
  rw [← v,raw_to_letter]
  cases l <;> cases p <;> simp only [phase,sgn,Bool.false_eq_true,if_false,if_true,norm_neg,
    amp_sq (by norm_num : 0 ≤ (1:ℝ)/2)]

/-- A private port swap changes the sign of the singlet only. The identity
holds after every linear filter on the reference. -/
theorem singlet (T : G →ₗ[ℂ] K) (u v : G) :
    (‖T (u + amp (1/4) v)‖^2 + ‖T (u - amp (1/4) v)‖^2)/2 = ‖T u‖^2 + ‖T v‖^2/4 := by
  rw [map_add,map_sub,@norm_add_sq ℂ,@norm_sub_sq ℂ]
  have a : T (amp (1/4) v) = amp (1/4) (T v) := T.map_smul _ _
  rw [a,amp_sq (by norm_num)]
  ring

end Quantum.Spin

end

/-! ## Gates -/

noncomputable section
open Real Matrix
namespace Quantum.Spin.Gates

abbrev Gate := Matrix (Fin 4) (Fin 4) ℝ
def h : ℝ := √2/2
def u : ℝ := cos (π/8)
def v : ℝ := sin (π/8)

def hz : Gate := !![h,0,h,0; 0,-h,0,-h; h,0,-h,0; 0,-h,0,h]
def cnot : Gate := !![1,0,0,0; 0,1,0,0; 0,0,0,1; 0,0,1,0]
def rot : Gate := !![u^2,-(u*v),-(u*v),v^2; u*v,u^2,-v^2,-(u*v);
    u*v,-v^2,u^2,-(u*v); v^2,u*v,u*v,u^2]
def ih : Gate := !![h,h,0,0; h,-h,0,0; 0,0,h,h; 0,0,h,-h]
def swap : Gate := !![1,0,0,0; 0,0,1,0; 0,1,0,0; 0,0,0,1]
def bell : Gate := !![h,1/2,1/2,0; 0,-1/2,1/2,-h; 0,-1/2,1/2,h; h,-1/2,-1/2,0]
def detector (s : ℝ) : Gate := !![1/2,0,h,-s/2; 1/2,h,0,s/2;
    1/2,-h,0,s/2; -1/2,0,h,s/2]

lemma hs : h^2 = 1/2 := by rw [h,div_pow,Real.sq_sqrt (by norm_num)];norm_num
lemma angles : u^2 = (1+h)/2 ∧ v^2 = (1-h)/2 ∧ u*v = h/2 := by
  have a := Real.cos_two_mul (π/8)
  have b := Real.sin_two_mul (π/8)
  rw [show 2*(π/8)=π/4 by ring,Real.cos_pi_div_four] at a
  rw [show 2*(π/8)=π/4 by ring,Real.sin_pi_div_four] at b
  unfold u v h
  refine ⟨by linarith,by linarith [Real.sin_sq_add_cos_sq (π/8)],by linarith⟩

set_option maxHeartbeats 1600000 in
theorem columns : rot * (cnot * hz) = bell := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [rot,cnot,hz,bell,Matrix.mul_apply,Fin.sum_univ_succ,angles.1,angles.2.1,angles.2.2] <;>
    linarith only [hs]

set_option maxHeartbeats 1600000 in
theorem raw : ih * (rot * (cnot * hz)) = detector 1 ∧
    ih * (swap * (rot * (cnot * hz))) = detector (-1) := by
  rw [columns]
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [ih,bell,swap,detector,Matrix.mul_apply,Fin.sum_univ_succ] <;> linarith only [hs]

end Quantum.Spin.Gates

end
