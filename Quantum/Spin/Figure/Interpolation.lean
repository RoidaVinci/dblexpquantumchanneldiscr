import Quantum.Spin.Figure.PlotData

/-! # Accuracy between consecutive plotted points -/

noncomputable section
open Real Set
namespace Quantum.Spin.Plot
set_option maxHeartbeats 2000000

def mix (t a b : ℝ) := (1-t)*a+t*b

lemma mono {t a b x y : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (ha : a ≤ x) (hb : b ≤ y) :
    mix t a b ≤ mix t x y := add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht.2))
      (mul_le_mul_of_nonneg_left hb ht.1)

lemma pos {t a b : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ mix t a b := by
  simpa [mix] using mono ht ha hb

lemma concave {t x y a b : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    mix t (gain x y) (gain a b) ≤ gain (mix t x a) (mix t y b) := by
  have c {s u v : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u) (hv : 0 ≤ v) :
      Cone (s*u) (s*v) (s*gain u v) := by
    refine ⟨by positivity,by positivity,?_⟩
    rw [mul_pow,gain_sq hu hv];exact le_of_eq (by ring)
  apply le_gain
  rw [← mul_assoc]
  exact ((c (sub_nonneg.mpr ht.2) hx hy).add (c ht.1 ha hb)).sq

def combine (t : ℝ) (P Q : Point) : Point :=
  ⟨mix t P.c Q.c,mix t P.b Q.b,mix t P.a Q.a,mix t P.u Q.u,mix t P.v Q.v,mix t P.w Q.w⟩

theorem feasible_mix {t d e a b : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (A : Feasible d e) (B : Feasible a b) :
    Feasible (mix t d a) (mix t e b) := by
  obtain ⟨P,⟨c,f,g,u,v,w,m⟩,l,h⟩ := (frontier _ _).mp A
  obtain ⟨Q,⟨C,F,G,U,V,W,M⟩,L,H⟩ := (frontier _ _).mp B
  refine (frontier _ _).mpr ⟨combine t P Q,?_,(mono ht l L).trans ?_,le_trans ?_ (mono ht h H)⟩
  · refine ⟨pos ht c C,pos ht f F,pos ht g G,pos ht u U,pos ht v V,pos ht w W,?_⟩
    unfold Point.z at m M ⊢
    simp only [combine,mix];linear_combination (1-t)*m + t*M
  · simp only [Point.early,combine]
    have S := add_le_add (add_le_add (concave ht c u C U) (concave ht f v F V)) (concave ht g w G W)
    exact le_trans (le_of_eq (by unfold mix;ring)) S
  · have Z : 0 ≤ P.z := by unfold Point.z;positivity
    have Y : 0 ≤ Q.z := by unfold Point.z;positivity
    have a0 := concave (x:=P.z/4) (y:=P.z/8) (a:=Q.z/4) (b:=Q.z/8) ht
      (by positivity) (by positivity) (by positivity) (by positivity)
    have a1 := concave (x:=P.c/2+P.a) (y:=P.u/2+P.w) (a:=Q.c/2+Q.a) (b:=Q.u/2+Q.w)
      ht (by positivity) (by positivity) (by positivity) (by positivity)
    have a2 := concave (x:=P.b+P.u/2) (y:=P.v+P.c/2) (a:=Q.b+Q.u/2) (b:=Q.v+Q.c/2)
      ht (by positivity) (by positivity) (by positivity) (by positivity)
    have S := add_le_add (add_le_add a0 a1) a2
    have U0 : mix t P.good Q.good ≤ (combine t P Q).good := by
      refine le_trans (le_of_eq ?_) (le_trans S (le_of_eq ?_))
      · unfold Point.good mix;ring
      · simp only [Point.good,Point.z,combine,mix];ring_nf
    unfold Point.intact mix
    unfold mix at U0
    linarith only [U0]

def Segment (T : Witness) := ∀ t ∈ Icc (0:ℝ) 1,
  let d := mix t T.d T.nextD
  let e := mix t T.e T.nextE
  Feasible d (e+eps) ∧ ∀ p : ℝ, Feasible d p → e-tol ≤ p

theorem segment {T : Witness} (h : Checked T) (next : Feasible T.nextD ((T.nextE:ℝ)+eps)) :
    Segment T := by
  intro t ht
  dsimp only
  constructor
  · convert feasible_mix ht h.upper next using 1;unfold mix;ring
  · intro p hp
    have le : (eps:ℝ) ≤ tol := by norm_num [eps,tol]
    have y := mono ht (le_trans (sub_le_sub_left le _) h.left) h.right
    have g := h.lower _ _ hp
    simp only [mix,line] at y g ⊢
    linarith only [y,g]

theorem endpoint : Feasible w78.nextD ((w78.nextE:ℝ)+eps) ∧
    ∀ p : ℝ, Feasible w78.nextD p → (w78.nextE:ℝ)-1/10000000 ≤ p := by
  constructor
  · refine (frontier _ _).mpr ⟨Endpoint.point,Endpoint.witness.1,?_,?_⟩
    · rw [Endpoint.witness.2.1];apply Real.le_sqrt_of_sq_le;norm_num [w78]
    · rw [Point.intact,Endpoint.witness.2.2]
      have s : (1.41421356237:ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
      norm_num [eps,w78];linarith only [s]
  · have u : Dual 0.707106781186548 0.942809041582063 10000 7071.98115820 0.353553390593273763 := by
      constructor <;> norm_num [Block]
    intro p hp
    obtain ⟨P,ok,b,e⟩ := (frontier _ _).mp hp
    norm_num [w78] at b ⊢
    unfold Point.intact at e
    linarith only [u.bound ok,b,e]

inductive Verified : List Witness → Prop where
  | last : Verified [w78]
  | step {T U : Witness} {L : List Witness} (h : Valid T)
      (d : T.nextD = U.d) (e : T.nextE = U.e) (tail : Verified (U::L)) : Verified (T::U::L)

lemma Verified.all {L : List Witness} (h : Verified L) : ∀ T ∈ L, Checked T ∧ Segment T := by
  induction h with
  | last =>
    intro T ht
    obtain rfl := List.mem_singleton.mp ht
    exact ⟨sound w78_ok,segment (sound w78_ok) endpoint.1⟩
  | @step T U L v d e _ ih =>
    intro P hp
    rcases List.mem_cons.mp hp with rfl | h'
    · refine ⟨sound v,segment (sound v) ?_⟩
      rw [d,e];exact (ih U List.mem_cons_self).1.upper
    · exact ih P h'

def samples := [w00,w01,w02,w03,w04,w05,w06,w07,w08,w09,w10,w11,w12,w13,w14,w15,
  w16,w17,w18,w19,w20,w21,w22,w23,w24,w25,w26,w27,w28,w29,w30,w31,w32,w33,w34,w35,
  w36,w37,w38,w39,w40,w41,w42,w43,w44,w45,w46,w47,w48,w49,w50,w51,w52,w53,w54,w55,
  w56,w57,w58,w59,w60,w61,w62,w63,w64,w65,w66,w67,w68,w69,w70,w71,w72,w73,w74,w75,
  w76,w77,w78]

set_option maxRecDepth 6000 in
theorem verified : Verified samples := by
  unfold samples
  repeat' first | exact Verified.last | (refine Verified.step ?_ rfl rfl ?_; decide +kernel)

theorem curve : samples.length = 79 ∧ ∀ T ∈ samples, Checked T ∧ Segment T :=
  ⟨rfl,verified.all⟩

theorem interpolation {T : Witness} (h : T ∈ samples) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    let d := mix t T.d T.nextD
    let e := mix t T.e T.nextE
    |100 * (sInf {p | Feasible d p} - e)| ≤ 0.011 := by
  dsimp only
  obtain ⟨up,lo⟩ := (curve.2 T h).2 t ht
  let S := {p | Feasible (mix t T.d T.nextD) p}
  have a := le_csInf (s:=S) ⟨_,up⟩ lo
  have b := csInf_le (s:=S) ⟨_,lo⟩ up
  dsimp only [S] at a b
  norm_num [tol,eps] at a b
  rw [abs_le];constructor <;> linarith only [a,b]

end Quantum.Spin.Plot
