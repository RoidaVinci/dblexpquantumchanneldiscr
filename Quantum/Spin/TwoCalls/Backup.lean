import Quantum.Spin.TwoCalls.Preparation

/-! # The backup frontier and noisy sign bounds -/

noncomputable section
open Set Real
namespace Quantum.Spin

/-- Upward closure in error and downward closure in backup bias. All three
reference spaces are quantified independently, without dimension bounds. -/
def Feasible (d p : ℝ) := ∃ (H G K : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (_ : NormedAddCommGroup G) (_ : InnerProductSpace ℂ G) (_ : NormedAddCommGroup K)
    (_ : InnerProductSpace ℂ K) (T : Prep H G) (A : Circuit balanced (Double G) 1)
    (U : Prep (Double G) K) (L R : Circuit balanced (Double K) 0) (x : H) (b : ℝ),
    ‖x‖=1 ∧ d ≤ b ∧ BackupTest U (T.B balanced x 0) (T.B balanced 0 x) b ∧
    (Circuit.call T A (.call U L R)).error x 0 / 2 ≤ p

theorem frontier (d p : ℝ) : Feasible d p ↔ ∃ P : Point, P.ok ∧ d ≤ P.early ∧ P.intact ≤ p := by
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,_,T,A,U,L,R,x,b,hx,hd,w,he⟩
    obtain ⟨P,h,g,l⟩ := reduce_two T A U L R x hx w
    exact ⟨P,h,hd.trans g,l.trans he⟩
  · rintro ⟨P,h,g,l⟩
    obtain ⟨T,A,U,L,R,w,e⟩ := attain_two P h
    exact ⟨Bit,ℂ,Bit,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
      inferInstance,T,A,U,L,R,front 1,P.early,by simp [front,both],g,
      ⟨ℂ,inferInstance,inferInstance,Xbasis,Xbasis,Xbasis,w⟩,e.trans_le l⟩

theorem eighty_percent :
    (∀ p : ℝ, Feasible 0.6 p → 0.03448450429 ≤ p) ∧
      ∃ p : ℝ, Feasible 0.6 p ∧ p < 0.03448450440 := by
  refine ⟨?_,backup.intact,(frontier _ _).mpr ⟨backup,backup_upper.1,backup_upper.2.1,le_rfl⟩,
    backup_upper.2.2⟩
  intro p h
  obtain ⟨P,hP,g,l⟩ := (frontier _ _).mp h
  exact (backup_lower hP g).trans l

def average (d p : ℝ) := (8*p+(1-d)/2)/9

theorem one_in_nine :
    (∀ d p : ℝ, Feasible d p → 0.05227675144838 < average d p) ∧
    ∃ d p : ℝ, Feasible d p ∧ average d p < 0.05227675144840 ∧
      p ∈ Ioo 0.0371840356188 0.0371840356189 ∧ (1-d)/2 ∈ Ioo 0.1730184780848 0.1730184780850 := by
  refine ⟨?_,protectedPoint.early,protectedPoint.intact,(frontier _ _).mpr
    ⟨protectedPoint,protected_upper.1,le_rfl,le_rfl⟩,protected_upper.2⟩
  intro d p h
  obtain ⟨P,hP,g,l⟩ := (frontier _ _).mp h
  have lo := protected_lower hP
  unfold average
  unfold Point.mean Point.missing at lo
  linarith only [lo,g,l]

theorem intactMean : average 0 (Circuit.optimum balanced 2) ∈ Ioo 0.07866953 0.07866954 := by
  unfold average
  constructor <;> linarith only [two_lower,two_upper]

lemma point_endpoint (P : Point) (h : P.ok) : P.early ≤ √(1/2) := by
  obtain ⟨hc,hb,ha,hu,hv,hw,eq⟩ := h
  have a : Cone P.c P.u (gain P.c P.u) := ⟨hc,hu,(gain_sq hc hu).le⟩
  have b : Cone P.b P.v (gain P.b P.v) := ⟨hb,hv,(gain_sq hb hv).le⟩
  have c : Cone P.a P.w (gain P.a P.w) := ⟨ha,hw,(gain_sq ha hw).le⟩
  have u := ((a.add b).add c).sq
  unfold Point.z at eq
  apply Real.le_sqrt_of_sq_le
  unfold Point.early
  nlinarith only [u,sq_nonneg (P.c+P.b+P.a-1/2),congrArg (fun t => t*(P.c+P.b+P.a)) eq]

/-- A sign flipped without warning is a binary symmetric channel acting
on the final answer whenever sign reversal interchanges the two settings.
The result optimizes over the same entire family of decoders. -/
theorem unannounced {S : Set ℝ} {p e : ℝ} (best : IsLeast S e) (hp : p ∈ Icc (0:ℝ) (1/2)) :
    IsLeast ((fun a => (1-p)*a+p*(1-a)) '' S) (p+(1-2*p)*e) := by
  refine ⟨⟨e,best.1,by ring⟩,?_⟩
  rintro _ ⟨a,h,rfl⟩
  nlinarith only [mul_nonneg (show 0 ≤ 1-2*p by linarith [hp.2]) (sub_nonneg.mpr (best.2 h))]

end Quantum.Spin
