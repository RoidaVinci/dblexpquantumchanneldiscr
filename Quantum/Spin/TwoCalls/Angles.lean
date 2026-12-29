import Quantum.Spin.TwoCalls.Optimum
import Mathlib.Analysis.Real.Pi.Bounds
import Quantum.Spin.TwoCalls.Frontier

/-! # Certified settings for the laboratory angles -/

/-! ## Angle Bounds -/

noncomputable section
open Real Set
namespace Quantum.Spin.Angles

def grid : ℕ := 10^34
def step (a d : ℕ) : ℕ := 2*a^2/grid+d-grid
def iterate (a d : ℕ) : ℕ → ℕ
  | 0 => a
  | n+1 => step (iterate a d n) d

lemma gpos : (0:ℝ) < grid := by norm_num [grid]
lemma gridpos : 0 < grid := by norm_num [grid]

lemma division (a : ℕ) :
    ((2*a^2/grid:ℕ):ℝ)*grid ≤ 2*(a:ℝ)^2 ∧
    2*(a:ℝ)^2 ≤ (((2*a^2/grid:ℕ):ℝ)+1)*grid := by
  constructor
  · exact_mod_cast Nat.div_mul_le_self (2*a^2) grid
  · exact_mod_cast (show 2*a^2 ≤ (2*a^2/grid+1)*grid by
      have v := Nat.mod_add_div (2*a^2) grid
      have w := Nat.mod_lt (2*a^2) gridpos
      rw [Nat.add_mul,Nat.mul_comm (2*a^2/grid),one_mul];omega)

lemma step_lo {x : ℝ} (a : ℕ) (h : (a:ℝ) ≤ grid*cos x) (pos : 0 ≤ cos (2*x)) :
    (step a 0:ℝ) ≤ grid*cos (2*x) := by
  unfold step;rw [Nat.add_zero]
  by_cases t : grid ≤ 2*a^2/grid
  · rw [Nat.cast_sub t,cos_two_mul]
    apply le_of_mul_le_mul_right _ gpos
    linarith only [(division a).1,pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) a) h 2]
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge t),Nat.cast_zero]; exact mul_nonneg gpos.le pos

lemma step_hi {x : ℝ} (a : ℕ) (h : grid*cos x ≤ (a:ℝ)) (p : 0 ≤ cos x) :
    grid*cos (2*x) ≤ (step a 1:ℝ) := by
  have g : ((2*a^2/grid:ℕ):ℝ)+1 ≤ (step a 1:ℝ)+grid := by
    exact_mod_cast (show 2*a^2/grid+1 ≤ step a 1 + grid by unfold step;omega)
  rw [cos_two_mul]
  apply le_of_mul_le_mul_right _ gpos
  linarith only [(division a).2,pow_le_pow_left₀ (mul_nonneg gpos.le p) h 2,
    mul_le_mul_of_nonneg_right g gpos.le]

theorem double (n a b : ℕ) (x : ℝ) (hx : 0 ≤ x) (endp : 2^n*x ≤ π/2)
    (start : (a:ℝ) ≤ grid*cos x ∧ grid*cos x ≤ (b:ℝ)) :
    (iterate a 0 n:ℝ) ≤ grid*cos (2^n*x) ∧ grid*cos (2^n*x) ≤ (iterate b 1 n:ℝ) := by
  induction n with
  | zero => simpa [iterate] using start
  | succ n ih =>
    rw [pow_succ',mul_assoc] at endp ⊢
    have t : 0 ≤ 2^n*x := by positivity
    have h : 2^n*x ≤ π/2 := by linarith
    obtain ⟨l,u⟩ := ih h
    have p := Real.pi_pos
    exact ⟨step_lo _ l (Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) endp),
      step_hi _ u (Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) h)⟩

def deg (d : ℝ) := d*π/180
def piLo : ℝ := 3.14159265358979323846
def piHi : ℝ := 3.14159265358979323847

theorem initial (d : ℝ) (hd : d ∈ Icc (0:ℝ) 90) (a b : ℕ)
    (lo : (a:ℝ) ≤ grid*(1-(d*piHi/180/2^22)^2/2-(1/2000000:ℝ)^4*(5/96)))
    (hi : grid*(1-(d*piLo/180/2^22)^2/2+(1/2000000:ℝ)^4*(5/96)) ≤ (b:ℝ)) :
    (iterate a 0 22:ℝ) ≤ grid*cos (deg d) ∧ grid*cos (deg d) ≤ (iterate b 1 22:ℝ) := by
  let x := deg d/2^22
  have p := hd.1
  have h : 0 ≤ x := by unfold x deg;positivity
  have u : x ≤ 1/2000000 := by unfold x deg; nlinarith only [mul_le_mul hd.2 Real.pi_lt_d20.le Real.pi_pos.le (by norm_num)]
  have g := Real.cos_bound (x:=x) (by rw [abs_of_nonneg h];linarith)
  rw [abs_of_nonneg h] at g
  have q := abs_le.mp (g.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h u 4) (by norm_num)))
  have l : d*piLo/180/2^22 ≤ x := by unfold x deg piLo;gcongr;exact Real.pi_gt_d20.le
  have r : x ≤ d*piHi/180/2^22 := by unfold x deg piHi;gcongr;exact Real.pi_lt_d20.le
  have m : (2:ℝ)^22*x = deg d := by unfold x;field_simp
  have e : 2^22*x ≤ π/2 := by rw [m,deg];linarith only [mul_le_mul_of_nonneg_right hd.2 Real.pi_pos.le]
  rw [← m]
  apply double _ _ _ _ h e
  constructor
  · apply lo.trans; apply mul_le_mul_of_nonneg_left _ gpos.le
    linarith only [q.1,pow_le_pow_left₀ h r 2]
  · apply le_trans _ hi; apply mul_le_mul_of_nonneg_left _ gpos.le
    linarith only [q.2,pow_le_pow_left₀ (by unfold piLo;positivity) l 2]

lemma certify (d : ℝ) (a l u : ℕ) (hd : d ∈ Icc (0:ℝ) 90)
    (lo : ((a-40000000:ℕ):ℝ) ≤ grid*(1-(d*piHi/180/2^22)^2/2-(1/2000000:ℝ)^4*(5/96)))
    (hi : grid*(1-(d*piLo/180/2^22)^2/2+(1/2000000:ℝ)^4*(5/96)) ≤ ((a+40000000:ℕ):ℝ))
    (cert : l*grid ≤ iterate (a-40000000) 0 22 * 10^13 ∧ iterate (a+40000000) 1 22 * 10^13 ≤ u*grid) :
    cos (deg d) ∈ Icc ((l:ℝ)/10^13) ((u:ℝ)/10^13) := by
  obtain ⟨g,h⟩ := initial d hd _ _ lo hi
  have p : (l:ℝ)*grid ≤ (iterate (a-40000000) 0 22:ℝ)*10^13 := by exact_mod_cast cert.1
  have q : (iterate (a+40000000) 1 22:ℝ)*10^13 ≤ (u:ℝ)*grid := by exact_mod_cast cert.2
  constructor
  · rw [div_le_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ gpos;linarith only [p,g]
  · rw [le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ gpos;linarith only [q,h]

theorem v1 : cos (deg 56) ∈ Icc 0.5591929034706 0.5591929034709 := by
  convert certify 56 9999999999999728493029223523601686 5591929034706 5591929034709
    (by norm_num) (by norm_num [grid,piHi]) (by norm_num [grid,piLo]) (by decide +kernel) using 2 <;> norm_num

theorem w1 : cos (deg 37) ∈ Icc 0.7986355100472 0.7986355100474 := by
  convert certify 37 9999999999999881475432719070092700 7986355100472 7986355100474
    (by norm_num) (by norm_num [grid,piHi]) (by norm_num [grid,piLo]) (by decide +kernel) using 2 <;> norm_num

theorem v2 : cos (deg 56.0111) ∈ Icc 0.5590322822464 0.5590322822466 := by
  convert certify 56.0111 9999999999999728385385435754728973 5590322822464 5590322822466
    (by norm_num) (by norm_num [grid,piHi]) (by norm_num [grid,piLo]) (by decide +kernel) using 2 <;> norm_num

theorem w2 : cos (deg 36.7192) ∈ Icc 0.8015753331211 0.8015753331213 := by
  convert certify 36.7192 9999999999999883267616932004503882 8015753331211 8015753331213
    (by norm_num) (by norm_num [grid,piHi]) (by norm_num [grid,piLo]) (by decide +kernel) using 2 <;> norm_num

end Quantum.Spin.Angles

end

/-! ## Angles -/

noncomputable section
open Real Set
namespace Quantum.Spin.Angles

def z (v : ℝ) := cos (deg v)^2
def c (v w : ℝ) := (1-z v)*cos (deg w)^2
def err (v w : ℝ) := (1-totalBias (z v) (c v w))/2
def early (v : ℝ) := (1+gain (1-z v) (z v/2))/2

lemma weights {v w a b d e z₀ z₁ c₀ c₁ : ℝ} (u : cos (deg v) ∈ Icc a b)
    (t : cos (deg w) ∈ Icc d e) (ha : 0 ≤ a) (hd : 0 ≤ d)
    (l : z₀ ≤ a^2) (r : b^2 ≤ z₁) (h : z₁ ≤ 1)
    (m : c₀ ≤ (1-z₁)*d^2) (n : (1-z₀)*e^2 ≤ c₁) :
    z v ∈ Icc z₀ z₁ ∧ c v w ∈ Icc c₀ c₁ := by
  have p : z₀ ≤ z v := l.trans (pow_le_pow_left₀ ha u.1 _)
  have q : z v ≤ z₁ := (pow_le_pow_left₀ (ha.trans u.1) u.2 _).trans r
  exact ⟨⟨p,q⟩,m.trans (mul_le_mul (sub_le_sub_left q _) (pow_le_pow_left₀ hd t.1 _)
    (sq_nonneg _) (sub_nonneg.mpr (q.trans h))), (mul_le_mul (sub_le_sub_left p _)
    (pow_le_pow_left₀ (hd.trans t.1) t.2 _) (sq_nonneg _) (by linarith)).trans n⟩

lemma box {x y xl xu yl yu a b : ℝ} (h : x ∈ Icc xl xu) (g : y ∈ Icc yl yu)
    (px : 0 ≤ xl) (py : 0 ≤ yl) (l : a^2 ≤ 4*(xl*yl)) (u : 4*(xu*yu) ≤ b^2) (hb : 0 ≤ b) :
    a ≤ gain x y ∧ gain x y ≤ b := by
  have i := mul_le_mul h.1 g.1 py (px.trans h.1)
  have j := mul_le_mul h.2 g.2 (py.trans g.1) ((px.trans h.1).trans h.2)
  exact enclosure ⟨by linarith,by linarith,hb⟩

lemma thirds {x y a b d e : ℝ} (h : x ∈ Icc a b) (g : y ∈ Icc d e) :
    x/4 ∈ Icc (a/4) (b/4) ∧ x/8 ∈ Icc (a/8) (b/8) ∧ x/2 ∈ Icc (a/2) (b/2) ∧
    y/2 ∈ Icc (d/2) (e/2) ∧ 1-x-y ∈ Icc (1-b-e) (1-a-d) ∧ 1-x ∈ Icc (1-b) (1-a) := by
  simp only [Set.mem_Icc] at *
  obtain ⟨l,r⟩ := h;obtain ⟨p,q⟩ := g
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith

theorem laboratory : Play balanced 2 1 0 (2*err 56 37) ∧
    err 56 37 ∈ Ioo 0.0260169579 0.0260169580 ∧ early 56 ∈ Ioo 0.82780899 0.82780900 := by
  obtain ⟨zv,hc⟩ := weights (z₀:=0.3126967032917) (z₁:=0.3126967032924)
    (c₀:=0.4383748800278) (c₁:=0.4383748800290) v1 w1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨q,r,s,t,u,v⟩ := thirds zv hc
  have a := box (a:=0.110554979675) (b:=0.110554979678) q r (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have b := box (a:=0.370240975298) (b:=0.370240975302) t s (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have k := box (a:=0.467170129174) (b:=0.467170129180) u t (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have f := box (a:=0.65561799) (b:=0.655617995) v s (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_,?_,?_⟩
  · rw [err,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact twoPlay (by linarith [zv.1]) (by linarith [hc.1]) (by linarith [u.1])
  · rw [err,totalBias];constructor <;> linarith [a.1,a.2,b.1,b.2,k.1,k.2]
  · rw [early];constructor <;> linarith [f.1,f.2]

theorem optimized : Play balanced 2 1 0 (2*err 56.0111 36.7192) ∧ err 56.0111 36.7192 < 0.026003230 := by
  obtain ⟨zv,hc⟩ := weights (z₀:=0.3125170925934) (z₁:=0.3125170925941)
    (c₀:=0.4417235901990) (c₁:=0.4417235902003) v2 w2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨q,r,s,t,u,_⟩ := thirds zv hc
  have a := box (a:=0.11049147770) (b:=1) q r (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have b := box (a:=0.37154565283) (b:=1) t s (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have k := box (a:=0.46595640980) (b:=1) u t (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  constructor
  · rw [err,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact twoPlay (by linarith [zv.1]) (by linarith [hc.1]) (by linarith [u.1])
  · rw [err,totalBias];linarith [a.1,b.1,k.1]

end Quantum.Spin.Angles

end
