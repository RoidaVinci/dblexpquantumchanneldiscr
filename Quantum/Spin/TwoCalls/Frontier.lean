import Quantum.Spin.TwoCalls.Optimum

/-! # Reducing the backup tradeoff to real amplitudes -/

/-! ## Frontier -/

noncomputable section
open Real Set
namespace Quantum.Spin

/-- The squared reference amplitudes in Appendix B.5, Eq. (B9), ordered c,b,a. -/
structure Point where
  c : ℝ
  b : ℝ
  a : ℝ
  u : ℝ
  v : ℝ
  w : ℝ

namespace Point
def z (P : Point) := 2*(P.u+P.v+P.w)
def ok (P : Point) : Prop := 0 ≤ P.c ∧ 0 ≤ P.b ∧ 0 ≤ P.a ∧ 0 ≤ P.u ∧ 0 ≤ P.v ∧ 0 ≤ P.w ∧
  P.c+P.b+P.a+P.z=1
def good (P : Point) := gain (P.z/4) (P.z/8) + gain (P.c/2+P.a) (P.u/2+P.w) +
  gain (P.b+P.u/2) (P.v+P.c/2)
def early (P : Point) := gain P.c P.u + gain P.b P.v + gain P.a P.w
def intact (P : Point) := (1-P.good)/2
def missing (P : Point) := (1-P.early)/2
def mean (P : Point) := (8*P.intact+P.missing)/9
end Point

def Block (A B μ : ℝ) := 0 ≤ A ∧ 0 ≤ B ∧ μ^2 ≤ A*B

lemma Block.support {A B μ x y : ℝ} (h : Block A B μ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    μ * gain x y ≤ A*x+B*y := by
  obtain ⟨ha,hb,hs⟩ := h
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,gain,mul_pow,Real.sq_sqrt (mul_nonneg hx hy)]
  nlinarith only [sq_nonneg (A*x-B*y),mul_le_mul_of_nonneg_right hs (mul_nonneg hx hy)]

lemma amgm {s x y : ℝ} (hs : 0 < s) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    gain x y ≤ s*x+s⁻¹*y := by
  simpa using (show Block s s⁻¹ 1 from ⟨hs.le,by positivity,by rw [mul_inv_cancel₀ hs.ne'];norm_num⟩).support hx hy

/-- A bound for every point, with a rational upper enclosure `f` of 1/√8. -/
structure Dual (u v μ M f : ℝ) : Prop where
  up : 0 < u
  vp : 0 < v
  fp : 0 ≤ f
  fs : 1/8 ≤ f^2
  c : Block (M-(u+v⁻¹)/2) (2*(M-f)-(u⁻¹+v)/2) μ
  b : Block (M-v) (2*(M-f)-v⁻¹) μ
  a : Block (M-u) (2*(M-f)-u⁻¹) μ

theorem Dual.bound {u v μ M f : ℝ} (h : Dual u v μ M f) {P : Point} (ok : P.ok) :
    P.good + μ*P.early ≤ M := by
  obtain ⟨hc,hb,ha,hu,hv,hw,eq⟩ := ok
  have A := h.c.support hc hu
  have B := h.b.support hb hv
  have C := h.a.support ha hw
  have E := amgm (x:=P.c/2+P.a) (y:=P.u/2+P.w) h.up (by positivity) (by positivity)
  have F := amgm (x:=P.b+P.u/2) (y:=P.v+P.c/2) h.vp (by positivity) (by positivity)
  have Z : gain (P.z/4) (P.z/8) ≤ f*P.z := by
    have hz : 0 ≤ P.z := by unfold Point.z; positivity
    apply gain_le (mul_nonneg h.fp hz)
    nlinarith only [mul_le_mul_of_nonneg_right h.fs (sq_nonneg P.z)]
  unfold Point.good Point.early
  have eq' := congrArg (fun a => M*a) eq
  unfold Point.z at eq' Z ⊢
  linarith only [A,B,C,E,F,Z,eq']

theorem dual80 : Dual 0.8267310948 0.9459623666 0.0821075598 0.9802955273 0.353553390593273763 := by
  constructor <;> norm_num [Block]

theorem dual9 : Dual 0.81552407120496 0.94463619069699 (1/8) 1.00737730924113 0.353553390593273763 := by
  constructor <;> norm_num [Block]

theorem backup_lower {P : Point} (ok : P.ok) (h : 0.6 ≤ P.early) :
    0.03448450429 ≤ P.intact := by
  unfold Point.intact
  linarith only [dual80.bound ok,h]

theorem protected_lower {P : Point} (ok : P.ok) :
    0.05227675144838 < P.mean := by
  unfold Point.mean Point.intact Point.missing
  linarith only [dual9.bound ok]

def backup : Point := ⟨0.3506830758,0.1959463117,0.0289774096,
    0.07657387885,0.03426086865,0.10136185395⟩
def protectedPoint : Point := ⟨0.3263256429883524,0.1828487713464862,0.0336521863763386,
    0.1032469829685685,0.0460655790242927,0.0792741376515502⟩

theorem backup_upper : backup.ok ∧ 0.6 ≤ backup.early ∧ backup.intact < 0.03448450440 := by
  have A : 0.15004565583003418 ≤ gain (backup.z/4) (backup.z/8) := le_gain (by norm_num [backup,Point.z])
  have B : 0.33783365422660290 ≤ gain (backup.c/2+backup.a) (backup.u/2+backup.w) := le_gain (by norm_num [backup])
  have C : 0.44315168116495054 ≤ gain (backup.b+backup.u/2) (backup.v+backup.c/2) := le_gain (by norm_num [backup])
  have D : 0.32773869689772409 ≤ gain backup.c backup.u := le_gain (by norm_num [backup])
  have E : 0.16386934853847022 ≤ gain backup.b backup.v := le_gain (by norm_num [backup])
  have F : 0.10839195467791007 ≤ gain backup.a backup.w := le_gain (by norm_num [backup])
  exact ⟨by norm_num [Point.ok,Point.z,backup], by unfold Point.early; linarith only [D,E,F],
    by unfold Point.intact Point.good; linarith only [A,B,C]⟩

lemma enclosure {p m a b : ℝ} (h : a^2 ≤ 4*(p*m) ∧ 4*(p*m) ≤ b^2 ∧ 0 ≤ b) :
    a ≤ gain p m ∧ gain p m ≤ b := ⟨le_gain h.1,gain_le h.2.2 h.2.1⟩

theorem protected_upper : protectedPoint.ok ∧ protectedPoint.mean < 0.05227675144840 ∧
    protectedPoint.intact ∈ Ioo 0.0371840356188 0.0371840356189 ∧
    protectedPoint.missing ∈ Ioo 0.1730184780848 0.1730184780850 := by
  let P := protectedPoint
  have A := enclosure (a:=0.16163520540761587) (b:=0.16163520540761588)
    (p:=P.z/4) (m:=P.z/8) (by norm_num [P,protectedPoint,Point.z])
  have B := enclosure (a:=0.32101475298559712) (b:=0.32101475298559713)
    (p:=P.c/2+P.a) (m:=P.u/2+P.w) (by norm_num [P,protectedPoint])
  have C := enclosure (a:=0.44298197036912528) (b:=0.44298197036912529)
    (p:=P.b+P.u/2) (m:=P.v+P.c/2) (by norm_num [P,protectedPoint])
  have D := enclosure (a:=0.36710836603828894) (b:=0.36710836603828895)
    (p:=P.c) (m:=P.u) (by norm_num [P,protectedPoint])
  have E := enclosure (a:=0.18355418301914436) (b:=0.18355418301914437)
    (p:=P.b) (m:=P.v) (by norm_num [P,protectedPoint])
  have F := enclosure (a:=0.10330049477274517) (b:=0.10330049477274518)
    (p:=P.a) (m:=P.w) (by norm_num [P,protectedPoint])
  refine ⟨by norm_num [Point.ok,Point.z,protectedPoint],?_,?_,?_⟩
  · change P.mean < _
    unfold Point.mean Point.intact Point.missing Point.good Point.early
    linarith only [A.1,B.1,C.1,D.1,E.1,F.1]
  · change P.intact ∈ _
    unfold Point.intact Point.good
    constructor <;> linarith only [A.1,A.2,B.1,B.2,C.1,C.2]
  · change P.missing ∈ _
    unfold Point.missing Point.early
    constructor <;> linarith only [D.1,D.2,E.1,E.2,F.1,F.2]

end Quantum.Spin

end

/-! ## Reduction -/

noncomputable section
open Real Set
namespace Quantum.Spin
variable {H G K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {n : ℕ}

lemma gain_sq {p m : ℝ} (hp : 0 ≤ p) (hm : 0 ≤ m) : (gain p m)^2 = 4*p*m := by
  rw [gain,mul_pow,Real.sq_sqrt (mul_nonneg hp hm)];ring
lemma gain_nonneg (p m : ℝ) : 0 ≤ gain p m := by unfold gain; positivity
lemma gain_add {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    gain a b + gain c d ≤ gain (a+c) (b+d) := by
  have u : Cone a b (gain a b) := ⟨ha,hb,(gain_sq ha hb).le⟩
  have v : Cone c d (gain c d) := ⟨hc,hd,(gain_sq hc hd).le⟩
  exact le_gain (by linarith only [(u.add v).sq])

lemma gain_mono {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : a ≤ c) (hd : b ≤ d) :
    gain a b ≤ gain c d := by
  unfold gain
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul hc hd hb (ha.trans hc))) (by norm_num)

def weights (T : Prep H G) (x y : H) : Point :=
  ⟨‖T.c x‖^2,‖T.b x‖^2,‖T.a x‖^2,‖T.c y‖^2,‖T.b y‖^2,‖T.a y‖^2⟩
def finish (P : Point) := gain (P.c/2+P.a) (P.u/2+P.w) + gain (P.b+P.u/2) (P.v+P.c/2)

def First (z : ℝ) := gain (z/2) (z/4)

lemma first_sq {z : ℝ} (hz : 0 ≤ z) : (First z)^2 = z^2/2 := by
  rw [First,gain_sq (by positivity) (by positivity)];ring

lemma final_bias (C : Circuit balanced H 0) (x y : H) :
    ‖x‖^2+‖y‖^2-C.error x y ≤ gain (‖x‖^2) (‖y‖^2) := by
  cases C with
  | read M =>
    have h := read_lower M x y
    rw [Circuit.error,gain,Real.sqrt_mul (sq_nonneg _)]
    nlinarith only [h,Real.sq_sqrt (sq_nonneg ‖x‖),Real.sq_sqrt (sq_nonneg ‖y‖)]

lemma final_pair (T : Prep H G) (L R : Circuit balanced (Double G) 0) (x y : H) :
    ‖x‖^2+‖y‖^2-(Circuit.call T L R).error x y ≤ finish (weights T x y) := by
  have a := final_bias L (T.A balanced x) (T.A balanced y)
  have b := final_bias R (T.B balanced x y) (T.B balanced y x)
  rw [← T.conserve balanced x y,Circuit.error]
  have h := add_le_add a b
  rw [← add_sub_add_comm] at h
  simp only [Prep.A_sq,Prep.B_sq,balanced,one_div,inv_mul_eq_div,finish,weights] at h ⊢
  exact h

lemma one_call (C : Circuit balanced H 1) (x : H) :
    ‖x‖^2-C.error x 0 ≤ First (‖x‖^2) := by
  cases C with
  | call T L R =>
    have h := final_pair T L R x 0
    simp only [weights,finish,map_zero,norm_zero,zero_pow (by decide : 2 ≠ 0),
      zero_div,add_zero,zero_add,gain,mul_zero,Real.sqrt_zero] at h
    refine h.trans ?_
    apply le_gain
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    have u : ‖T.b x‖^2+‖T.c x‖^2 ≤ ‖x‖^2 := by linarith only [T.mass x,sq_nonneg ‖T.a x‖]
    nlinarith only [pow_le_pow_left₀ (by positivity) u 2,sq_nonneg (‖T.b x‖^2-‖T.c x‖^2)]

def shifted (P : Point) (w : ℝ) : Point := {P with c:=P.c+w/2,b:=P.b+w/2}

lemma shifted_bound (T : Prep H G) (x y : H) {w : ℝ} (hw : 0 ≤ w) :
    let P := weights T x y
    P.early ≤ (shifted P w).early ∧
    First (P.z/2+w)+finish P ≤ (shifted P w).good := by
  let P := weights T x y
  have a : 0 ≤ P.a := sq_nonneg _
  have b : 0 ≤ P.b := sq_nonneg _
  have c : 0 ≤ P.c := sq_nonneg _
  have u : 0 ≤ P.u := sq_nonneg _
  have v : 0 ≤ P.v := sq_nonneg _
  have k : 0 ≤ P.w := sq_nonneg _
  have z : 0 ≤ P.z := by unfold Point.z; positivity
  have w2 : 0 ≤ w/2 := by positivity
  have w4 : 0 ≤ w/4 := by positivity
  constructor
  · exact add_le_add (add_le_add (gain_mono c u (le_add_of_nonneg_right w2) le_rfl)
      (gain_mono b v (le_add_of_nonneg_right w2) le_rfl)) le_rfl
  · have m := gain_add (a:=P.b+P.u/2) (b:=P.v+P.c/2) (by positivity) (by positivity) w2 w4
    have j := gain_mono (a:=P.c/2+P.a) (b:=P.u/2+P.w) (c:=(P.c+w/2)/2+P.a)
      (by positivity) (by positivity) (by linarith) le_rfl
    have e : First (P.z/2+w) = gain (P.z/4) (P.z/8) + gain (w/2) (w/4) := by
      rw [show P.z/4=P.z/2/2 by ring,show P.z/8=P.z/2/4 by ring]
      have q (l : ℝ) (hl : 0 ≤ l) : First l = l * √(1/2) := by
        apply (sq_eq_sq₀ (gain_nonneg _ _) (by positivity)).mp
        rw [gain_sq (by positivity) (by positivity),mul_pow,Real.sq_sqrt (by norm_num)];ring
      change First _ = First _ + First _
      rw [q _ (by positivity),q _ (by positivity),q _ hw,add_mul]
    change First (P.z/2+w)+finish P ≤ (shifted P w).good
    rw [e,finish,Point.good]
    change _ ≤ gain (P.z/4) (P.z/8)+gain ((P.c+w/2)/2+P.a) (P.u/2+P.w) +
      gain (P.b+w/2+P.u/2) (P.v+(P.c+w/2)/2)
    rw [show P.b+w/2+P.u/2=P.b+P.u/2+w/2 by ring,show P.v+(P.c+w/2)/2=P.v+P.c/2+w/4 by ring]
    linarith only [j,m]

/-- Recovery can even be told the basis coordinate l. The coarse letter is
then a randomized function of l. The first A history has identical states. -/
def BackupTest (T : Prep H G) (x y : H) (d : ℝ) : Prop :=
  ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
    (M N O : G →ₗᵢ[ℂ] Double K),
    d = bias M (T.c x) (T.c y) + bias N (T.b x) (T.b y) + bias O (T.a x) (T.a y)

theorem BackupTest.bound {T : Prep H G} {x y : H} {d : ℝ} (h : BackupTest T x y d) :
    d ≤ (weights T x y).early := by
  obtain ⟨K,_,_,M,N,O,rfl⟩ := h
  have g (W : G →ₗᵢ[ℂ] Double K) (u v : G) : bias W u v ≤ gain (‖u‖^2) (‖v‖^2) :=
    le_gain (by linarith only [bias_le W u v])
  exact add_le_add (add_le_add (g M _ _) (g N _ _)) (g O _ _)

theorem reduce_two (T : Prep H G) (A : Circuit balanced (Double G) 1)
    (U : Prep (Double G) K) (L R : Circuit balanced (Double K) 0) (x : H) (hx : ‖x‖=1)
    {d : ℝ} (w : BackupTest U (T.B balanced x 0) (T.B balanced 0 x) d) :
    ∃ P : Point, P.ok ∧ d ≤ P.early ∧
      P.intact ≤ (Circuit.call T A (.call U L R)).error x 0 / 2 := by
  let X := T.B balanced x 0
  let Y := T.B balanced 0 x
  let P := weights U X Y
  have ez : P.z = ‖T.c x‖^2 := by
    change 2*(‖U.c Y‖^2+‖U.b Y‖^2+‖U.a Y‖^2) = _
    rw [U.mass,show ‖Y‖^2 = _ from T.B_sq balanced 0 x]
    simp [balanced]
  have ep : P.c+P.b+P.a = ‖T.b x‖^2 := by
    change ‖U.c X‖^2+‖U.b X‖^2+‖U.a X‖^2 = _
    rw [U.mass,show ‖X‖^2 = _ from T.B_sq balanced x 0]
    simp
  obtain ⟨g,h⟩ := shifted_bound U X Y (sq_nonneg ‖T.a x‖)
  refine ⟨shifted P (‖T.a x‖^2),?_,w.bound.trans g,?_⟩
  · have s := T.mass x
    rw [hx,one_pow] at s
    refine ⟨add_nonneg (sq_nonneg _) (by positivity),add_nonneg (sq_nonneg _) (by positivity),
      sq_nonneg _,sq_nonneg _,sq_nonneg _,sq_nonneg _,?_⟩
    change P.c+‖T.a x‖^2/2+(P.b+‖T.a x‖^2/2)+P.a+P.z=1
    linarith only [ep,ez,s]
  · have u := one_call A (T.A balanced x)
    have v := final_pair U L R X Y
    have m := T.conserve balanced x 0
    have eq : T.A balanced 0 = 0 := by apply WithLp.ofLp_injective 2; simp [Prep.A,amp,both]
    simp only [eq,hx,one_pow,norm_zero,zero_pow (by decide : 2 ≠ 0)] at m
    have e : ‖T.A balanced x‖^2 = P.z/2+‖T.a x‖^2 := by rw [ez,T.A_sq];simp [balanced];ring
    rw [← e] at h
    rw [Point.intact,Circuit.error,eq]
    dsimp only [P,X,Y] at *
    linarith only [m,u,v,h]

end Quantum.Spin

end
