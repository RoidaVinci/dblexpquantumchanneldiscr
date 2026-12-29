import Quantum.Spin.TwoCalls.Erasure

/-! # A measurement on the retained systems -/

noncomputable section
open Real Set Finset
namespace Quantum.Spin
variable {H G K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {D : Optics} {n : ℕ}

def halfRow (D : Optics) (T : Prep H G) (l j : Bool) (x y : H) :=
  if l then amp (1/2) (amp D.r (T.c x) + sgn j (T.a y))
  else amp (1/2) (amp D.t (T.c x) + sgn j (T.b x))

lemma row_pair (D : Optics) (T : Prep H G) (l j : Bool) (x y : H) :
    row D T true l j (x+y) = halfRow D T l j x y + halfRow D T l j y x ∧
    row D T false l (!j) (x-y) = halfRow D T l j x y - halfRow D T l j y x := by
  cases l <;> cases j <;>
    simp only [row,halfRow,sgn,Bool.not_true,Bool.not_false,if_true,Bool.false_eq_true,if_false,
      map_add,map_sub,amp,smul_add,smul_sub,smul_neg] <;> constructor <;> abel

lemma half_mass (D : Optics) (T : Prep H G) (x y : H) :
    (∑ l : Bool, ∑ j : Bool, ‖halfRow D T l j x y‖^2) = T.loss y x := by
  rw [Fintype.sum_bool]
  simp only [halfRow,if_true,Bool.false_eq_true,if_false,sign_mass,amp_sq D.hr.le,amp_sq D.ht.le,Prep.loss]
  linarith only [congrArg (· * ‖T.c x‖^2) D.total]

/-- On the second setting the sign is reversed before reading. The decoder
may depend on both raw outputs as well as on all surviving systems. -/
def flipped (D : Optics) (T : Prep H G) (V : Bool → Bool → G →ₗᵢ[ℂ] Double K) (x y : H) :=
  ∑ l : Bool, ∑ j : Bool, (vote (V l j) (row D T true l j (x+y)) -
    vote (V l j) (row D T false l (!j) (x-y)))/2

lemma ignore_sign (D : Optics) (T : Prep H G) (V : Bool → G →ₗᵢ[ℂ] Double K) (x y : H) :
    flipped D T (fun l _ => V l) x y = erased D T V x y := by
  simp only [flipped,erased,Fintype.sum_bool,Bool.not_true,Bool.not_false]; ring

lemma cone_bool {p m d : Bool → ℝ} (h : ∀ l, Cone (p l) (m l) (d l)) :
    Cone (∑ l, p l) (∑ l, m l) (∑ l, d l) := by
  simp only [Fintype.sum_bool]; exact (h true).add (h false)

theorem flipped_cone (D : Optics) (T : Prep H G) (V : Bool → Bool → G →ₗᵢ[ℂ] Double K) (x y : H) :
    Cone (‖x‖^2+‖y‖^2-T.loss x y) (T.loss x y) (flipped D T V x y) := by
  have h : ‖x‖^2+‖y‖^2-T.loss x y = T.loss y x := by
    unfold Prep.loss;linarith only [T.mass x,T.mass y]
  rw [h,← half_mass D T x y,← half_mass D T y x,flipped]
  apply cone_bool
  intro l
  apply cone_bool
  intro j
  rw [(row_pair D T l j x y).1,(row_pair D T l j x y).2]
  exact ⟨sq_nonneg _,sq_nonneg _,bias_le (V l j) _ _⟩

namespace Circuit

inductive Seen {D : Optics} : {H : Type} → [NormedAddCommGroup H] →
    [InnerProductSpace ℂ H] → {n : ℕ} → Circuit D H n → H → H → ℕ → ℝ → Prop
  | here {H G K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [NormedAddCommGroup G] [InnerProductSpace ℂ G] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
      {n : ℕ} {T : Prep H G} {L R : Circuit D (Double G) n} {x y : H}
      (V : Bool → Bool → G →ₗᵢ[ℂ] Double K) :
      Seen (.call T L R) x y 0 (flipped D T V x y)
  | later {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [NormedAddCommGroup G] [InnerProductSpace ℂ G] {n i : ℕ} {T : Prep H G}
      {L R : Circuit D (Double G) n} {x y : H} {a b : ℝ}
      (left : Seen L (T.A D x) (T.A D y) i a)
      (right : Seen R (T.B D x y) (T.B D y x) i b) : Seen (.call T L R) x y (i+1) (a+b)

lemma Seen.lost {T : Prep H G} {L R : Circuit D (Double G) n} {x y : H}
    (V : Bool → G →ₗᵢ[ℂ] Double K) : Seen (.call T L R) x y 0 (erased D T V x y) := by
  rw [← ignore_sign]; exact .here _

lemma Seen.external {T : Prep H G} {L R : Circuit D (Double G) n} {x y : H}
    (M : G →ₗᵢ[ℂ] Double K) : Seen (.call T L R) x y 0 (outside T M x y) := by
  rw [← no_letter_needed D]; exact .lost _

theorem Seen.cone {C : Circuit D H n} {x y : H} {i : ℕ} {d : ℝ} (h : Seen C x y i d) :
    Cone (‖x‖^2+‖y‖^2-C.defect x y i) (C.defect x y i) d := by
  induction h with
  | here V => exact flipped_cone _ _ V _ _
  | @later H G _ _ _ _ n i T L R x y a b l r ih jh =>
    rw [defect,← T.conserve D x y,add_sub_add_comm]
    exact ih.add jh

theorem every_observer {C : Circuit D H n} {x : H} (hx : ‖x‖=1)
    (he : C.error x 0 / 2 = optimum D n) {i : ℕ} (hi : i < n) {d : ℝ} (w : Seen C x 0 i d) : d=0 := by
  have h := w.cone.sq
  rw [C.optimal_zero x hx he hi,mul_zero] at h
  exact sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _))

/-- Includes tests on the reference alone, and on the reference together
with the surviving detector letter, by ignoring parts of the record. -/
def distinguish (C : Circuit D H n) (x : H) (i : ℕ) :=
  sSup (insert 0 {d : ℝ | Seen C x 0 i d})

lemma distinguish_sq (C : Circuit D H n) (x : H) (hx : ‖x‖=1) (i : ℕ) :
    (C.distinguish x i)^2 ≤ 4*(1-C.defect x 0 i)*(C.defect x 0 i) ∨ C.distinguish x i = 0 := by
  let S := insert 0 {d : ℝ | Seen C x 0 i d}
  by_cases w : ∃ d, Seen C x 0 i d
  · obtain ⟨d,h⟩ := w
    have bd (e : ℝ) (g : Seen C x 0 i e) : e^2 ≤ 4*(1-C.defect x 0 i)*(C.defect x 0 i) := by
      simpa [hx] using g.cone.sq
    have hp := (sq_nonneg d).trans (bd _ h)
    have sub : S ⊆ Set.Icc (-√(4*(1-C.defect x 0 i)*(C.defect x 0 i)))
        (√(4*(1-C.defect x 0 i)*(C.defect x 0 i))) := by
      intro e he
      apply abs_le.mp
      rw [Real.le_sqrt (abs_nonneg _) hp,sq_abs]
      rcases he with rfl|g
      · simpa using hp
      · exact bd _ g
    have h0 : (0:ℝ) ∈ S := mem_insert _ _
    have u := csSup_le (show S.Nonempty from ⟨0,h0⟩) (fun _ hz => (sub hz).2)
    have l := le_csSup (bddAbove_Icc.mono sub) h0
    exact Or.inl ((Real.le_sqrt l hp).mp u)
  · right
    have eq : {d | Seen C x 0 i d} = ∅ := Set.eq_empty_of_forall_notMem (fun d h => w ⟨d,h⟩)
    simp [distinguish,eq]

theorem full_penalty (C : Circuit D H n) (x : H) (hx : ‖x‖=1) :
    1 + D.t/D.r*(∑ i ∈ range n, (1-√(1-(C.distinguish x i)^2))) ≤ C.error x 0 / 2 / optimum D n := by
  have g := sum_le_sum (s:=range n) (fun i _ => price (C.pos x 0 i) (C.distinguish_sq x hx i))
  rw [← mul_sum] at g
  have op : 0 < optimum D n := half_pos (sheet D n).pos
  rw [le_div_iff₀ op]
  refine le_trans ?_ (C.defect_bound x hx)
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_left _ op.le
  apply add_le_add le_rfl
  exact (mul_le_mul_of_nonneg_left g (div_nonneg D.ht.le D.hr.le)).trans_eq (by ring)

theorem near_erased (C : Circuit balanced H 2) (x : H) (hx : ‖x‖=1)
    (h : C.error x 0 / 2 ≤ 0.026017) {d : ℝ} (w : C.Seen x 0 1 d) : 0.4837 < (1-d)/2 := by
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

end Circuit
end Quantum.Spin
