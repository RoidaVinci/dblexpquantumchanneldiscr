import Quantum.Spin.TwoCalls.Erasure

/-! # Rational bounds on the backup curve -/

noncomputable section
open Real Set
namespace Quantum.Spin.Plot

structure Witness where
  d : ℚ
  e : ℚ
  nextD : ℚ
  nextE : ℚ
  c : ℚ
  b : ℚ
  a : ℚ
  r : ℚ
  s : ℚ
  w : ℚ
  i : ℚ
  j : ℚ
  l : ℚ
  h : ℚ
  k : ℚ
  q : ℚ
  u : ℚ
  v : ℚ
  mu : ℚ
  M : ℚ

def f : ℚ := 353553390593273763/1000000000000000000
def eps : ℚ := 1/100000000
def tol : ℚ := 11/100000
def z (T : Witness) := 2*(T.r+T.s+T.w)

abbrev Guard (A B t : ℚ) := 0 ≤ A ∧ 0 ≤ B ∧ t^2 ≤ A*B
abbrev Valid (T : Witness) :=
  0 ≤ T.c ∧ 0 ≤ T.b ∧ 0 ≤ T.a ∧ 0 ≤ T.r ∧ 0 ≤ T.s ∧ 0 ≤ T.w ∧
  T.c+T.b+T.a+z T=1 ∧
  T.i^2 ≤ 4*(T.c*T.r) ∧ T.j^2 ≤ 4*(T.b*T.s) ∧ T.l^2 ≤ 4*(T.a*T.w) ∧
  T.d ≤ T.i+T.j+T.l ∧
  T.h^2 ≤ 4*((z T/4)*(z T/8)) ∧ T.k^2 ≤ 4*((T.c/2+T.a)*(T.r/2+T.w)) ∧
  T.q^2 ≤ 4*((T.b+T.r/2)*(T.s+T.c/2)) ∧ (1-(T.h+T.k+T.q))/2 ≤ T.e+eps ∧
  0 < T.u ∧ 0 < T.v ∧ 0 ≤ T.mu ∧
  Guard (T.M-(T.u+T.v⁻¹)/2) (2*(T.M-f)-(T.u⁻¹+T.v)/2) T.mu ∧
  Guard (T.M-T.v) (2*(T.M-f)-T.v⁻¹) T.mu ∧
  Guard (T.M-T.u) (2*(T.M-f)-T.u⁻¹) T.mu ∧
  T.e-eps ≤ (1-T.M+T.mu*T.d)/2 ∧ T.nextE-tol ≤ (1-T.M+T.mu*T.nextD)/2 ∧ T.d < T.nextD

def pt (T : Witness) : Point := ⟨T.c,T.b,T.a,T.r,T.s,T.w⟩

lemma liftGuard {A B t : ℚ} (h : Guard A B t) : Block (A:ℝ) (B:ℝ) (t:ℝ) := by
  exact ⟨by exact_mod_cast h.1,by exact_mod_cast h.2.1,by exact_mod_cast h.2.2⟩

def line (T : Witness) (d : ℝ) := (1-(T.M:ℝ)+T.mu*d)/2

structure Checked (T : Witness) : Prop where
  upper : Feasible T.d ((T.e:ℝ)+eps)
  lower : ∀ d e : ℝ, Feasible d e → line T d ≤ e
  left : (T.e:ℝ)-eps ≤ line T T.d
  right : (T.nextE:ℝ)-tol ≤ line T T.nextD
  ordered : T.d < T.nextD

set_option maxHeartbeats 1400000 in
theorem sound {T : Witness} (h : Valid T) : Checked T := by
  obtain ⟨c,b,a,r,s,w,m,i,j,l,d,h,k,q,e,u,v,mu,A,B,C,L,R,o⟩ := h
  have du : Dual T.u T.v T.mu T.M f := by
    refine ⟨by exact_mod_cast u,by exact_mod_cast v,by norm_num [f],by norm_num [f],?_,?_,?_⟩
    · simpa only [Rat.cast_sub,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_add,Rat.cast_inv,Rat.cast_div] using liftGuard A
    · simpa only [Rat.cast_sub,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_inv] using liftGuard B
    · simpa only [Rat.cast_sub,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_inv] using liftGuard C
  refine ⟨(frontier _ _).mpr ⟨pt T,?_,?_,?_⟩,?_,?_,?_,o⟩
  · unfold z at m
    simp only [Point.ok,pt,Point.z]
    exact ⟨by exact_mod_cast c,by exact_mod_cast b,by exact_mod_cast a,by exact_mod_cast r,
      by exact_mod_cast s,by exact_mod_cast w,by exact_mod_cast m⟩
  · simp only [Point.early,pt]
    refine le_trans (b:=(T.i:ℝ)+T.j+T.l) (by exact_mod_cast d) ?_
    exact add_le_add (add_le_add (le_gain (by exact_mod_cast i)) (le_gain (by exact_mod_cast j)))
      (le_gain (by exact_mod_cast l))
  · simp only [Point.intact,Point.good,Point.z,pt]
    unfold z at h
    refine le_trans (b:=(1-((T.h:ℝ)+T.k+T.q))/2) ?_ (by exact_mod_cast e)
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply sub_le_sub_left
    exact add_le_add (add_le_add (le_gain (by exact_mod_cast h)) (le_gain (by exact_mod_cast k)))
      (le_gain (by exact_mod_cast q))
  · intro D E hE
    obtain ⟨P,ok,g,lo⟩ := (frontier _ _).mp hE
    have y := mul_le_mul_of_nonneg_left g (show (0:ℝ) ≤ T.mu by exact_mod_cast mu)
    unfold Point.intact at lo
    unfold line
    linarith only [du.bound ok,lo,y]
  · unfold line;exact_mod_cast L
  · unfold line;exact_mod_cast R

end Quantum.Spin.Plot
