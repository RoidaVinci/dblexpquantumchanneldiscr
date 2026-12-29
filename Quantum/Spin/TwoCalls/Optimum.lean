import Quantum.Spin.Records.SignLoss
import Quantum.Spin.TwoCalls.Trials

/-! # Two-call bounds and the calibration premise -/

noncomputable section
open Real Set Finset
namespace Quantum.Spin
set_option maxHeartbeats 1500000

def k0 (s : ℝ) := s/(1-s)
def nextS (s : ℝ) := 2*s+k0 s

lemma firstLine (s : ℝ) (hs : s ∈ Ico (0:ℝ) 1) (ht : nextS s ∈ Ico (0:ℝ) 1) :
    Line balanced 1 s (k0 (nextS s)) := by
  exact .step (.leaf ht) (.leaf hs) (by simp only [balanced,nextS,k0]; ring)

theorem two_lower : 0.026003229 ≤ Circuit.optimum balanced 2 := by
  let s : ℝ := 0.052006458
  let a := 2*s+k0 (nextS s)
  have A := firstLine a (by norm_num [a,s,k0,nextS]) (by norm_num [a,s,k0,nextS])
  have B := firstLine s (by norm_num [s]) (by norm_num [s,k0,nextS])
  have h := (optimalPolicy balanced 2).run.bound
    (Line.step A B (by simp only [balanced,a]; ring))
  unfold Circuit.optimum
  dsimp only [s] at h
  linarith only [h]

def gain (p m : ℝ) := 2*√(p*m)

lemma gain_le {p m v : ℝ} (hv : 0 ≤ v) (h : 4*(p*m) ≤ v^2) : gain p m ≤ v := by
  rw [gain,mul_comm,← le_div_iff₀ (by norm_num : (0:ℝ)<2)]
  exact Real.sqrt_le_iff.mpr ⟨by positivity,by linarith⟩

lemma le_gain {p m v : ℝ} (h : v^2 ≤ 4*(p*m)) : v ≤ gain p m := by
  rw [gain,mul_comm,← div_le_iff₀ (by norm_num : (0:ℝ)<2)]
  exact Real.le_sqrt_of_sq_le (by linarith)

lemma lastPlay {p m : ℝ} (hp : 0 ≤ p) (hm : 0 ≤ m) : Play balanced 0 p m (p+m-gain p m) := by
  convert Play.read hp hm using 1
  rw [gain,Real.sqrt_mul hp]
  nlinarith only [Real.sq_sqrt hp, Real.sq_sqrt hm]

def totalBias (z c : ℝ) := gain (z/4) (z/8) + gain (c/2) (z/2) + gain (1-z-c) (c/2)

theorem twoPlay {z c : ℝ} (hz : 0 ≤ z) (hc : 0 ≤ c) (h : c ≤ 1-z) :
    Play balanced 2 1 0 (1-totalBias z c) := by
  have u := lastPlay (p:=z/8) (m:=0) (by positivity) le_rfl
  have v := lastPlay (p:=z/4) (m:=z/8) (by positivity) (by positivity)
  have x := lastPlay (p:=c/2) (m:=z/2) (by positivity) (by positivity)
  have y := lastPlay (p:=1-z-c) (m:=c/2) (by linarith) (by positivity)
  have A := Play.step (D:=balanced) (p:=balanced.r*z) (c:=z/4) (b:=z/4) (m:=0)
    (by positivity) (by positivity) le_rfl (by simp [balanced]; ring)
    (by convert u using 1; simp [balanced]; ring : Play balanced 0 _ _ (z/8+0-gain (z/8) 0))
    (by convert v using 1; simp [balanced]; ring : Play balanced 0 _ _ (z/4+z/8-gain (z/4) (z/8)))
  have B := Play.step (D:=balanced) (p:=1-z) (c:=c) (b:=1-z-c) (m:=balanced.t*z)
    hc (by linarith) (mul_nonneg balanced.ht.le hz) (by ring)
    (by convert x using 1 <;> simp [balanced] <;> ring : Play balanced 0 _ _ (c/2+z/2-gain (c/2) (z/2)))
    (by convert y using 1; simp [balanced]; ring : Play balanced 0 _ _ (1-z-c+c/2-gain (1-z-c) (c/2)))
  convert Play.step hz (by linarith : 0 ≤ 1-z) le_rfl (by ring : z+(1-z) = 1) A B using 1
  simp only [totalBias,gain,mul_zero,Real.sqrt_zero]
  ring

theorem two_upper : Circuit.optimum balanced 2 < 0.026003230 := by
  let z : ℝ := 0.312517092593768
  let c : ℝ := 0.4417235901996189
  have A : 0.1104914777048 ≤ gain (z/4) (z/8) := le_gain (by norm_num [z])
  have B : 0.3715456528332 ≤ gain (c/2) (z/2) := le_gain (by norm_num [z,c])
  have C : 0.4659564098099 ≤ gain (1-z-c) (c/2) := le_gain (by norm_num [z,c])
  have P := twoPlay (z:=z) (c:=c) (by norm_num [z]) (by norm_num [c]) (by norm_num [z,c])
  have l := (exact_optimum balanced 2).1.2 (show ∃ u, Run balanced 2 1 0 (1-totalBias z c) u from ⟨_,P.run⟩)
  unfold totalBias at l
  unfold Circuit.optimum
  linarith only [A,B,C,l]

theorem near {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (C : Circuit balanced H 2) (x : H) (hx : ‖x‖=1) (h : C.error x 0 / 2 ≤ 0.026017)
    {d : ℝ} (w : C.Watch x 0 1 d) : (1+d)/2 < 0.5163 := by
  have he := C.defect_bound x hx
  rw [sum_range_succ,sum_range_succ,sum_range_zero] at he
  have a := C.pos x 0 0
  have b := C.pos x 0 1
  have hd := w.cone.sq
  simp only [hx,one_pow,norm_zero,zero_pow (by decide : 2 ≠ 0),add_zero] at hd
  rw [show 2*balanced.t/balanced.r = 2 by norm_num [balanced]] at he
  have u := mul_le_mul_of_nonneg_right two_lower (show 0 ≤ 1+2*(0+C.defect x 0 0+C.defect x 0 1) by positivity)
  have t : C.defect x 0 1 < 0.000265 := by linarith only [a,u,he,h]
  nlinarith only [hd,t,sq_nonneg (C.defect x 0 1),sq_nonneg (d-0.0326)]

theorem calibrated {p q a b : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 1)
    (intact : Circuit.optimum balanced 2 ≤ a) (erased : 0.4837 ≤ b)
    (bad : (8*a+b)/9 - 0.005 ≤ p) (good : q ≤ 0.0522767514485+0.005) :
    Trials.pass 14000 880 p < 0.000016 ∧ 0.9976 < Trials.pass 14000 880 q :=
  trials hp hq (by linarith [two_lower]) (by linarith)

end Quantum.Spin
