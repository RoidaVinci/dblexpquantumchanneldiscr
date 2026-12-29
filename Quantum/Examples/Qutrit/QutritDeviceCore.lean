import Quantum.Examples.Qutrit.QutritIteration
import Quantum.Adaptive.Physical.Physical
import Quantum.Geometry.Choi.ChoiSpace

noncomputable section
open Set Real Quantum.Height
open Quantum.Individual (Channel)
open scoped InnerProductSpace
namespace Quantum.QutritDevice

abbrev Q := WithLp 2 (Double ℂ × ℂ)

def ket (x y z : ℂ) : Q := WithLp.toLp 2 (both x y,z)

@[simp] lemma ket_norm (x y z : ℂ) : ‖ket x y z‖^2 = ‖x‖^2 + ‖y‖^2 + ‖z‖^2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  exact congrArg (· + ‖z‖^2) (both_norm x y)

lemma qnorm (x : Q) : ‖x‖^2 = ‖x.fst.fst‖^2 + ‖x.fst.snd‖^2 + ‖x.snd‖^2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2]

def common : Q →ₗ[ℂ] Q where
  toFun u := ket u.snd (Qutrit.half u.fst.fst) 0
  map_add' := by
    intros; apply WithLp.ofLp_injective 2; simp [ket,both,Qutrit.half,mul_add]
    rfl
  map_smul' := by
    intros; apply WithLp.ofLp_injective 2; simp [ket,both,Qutrit.half,mul_left_comm]
    rfl

/-- `true` denotes the plus sign of the three-level channel in Appendix B.1. -/
def signed (p : Bool) : Q →ₗ[ℂ] Q where
  toFun u := ket u.fst.snd 0 (if p then Qutrit.half u.fst.fst else -Qutrit.half u.fst.fst)
  map_add' := by
    intros; apply WithLp.ofLp_injective 2; cases p <;> simp [ket,both,Qutrit.half,mul_add,add_comm]
    all_goals apply WithLp.ofLp_injective 2; simp
  map_smul' := by
    intros; apply WithLp.ofLp_injective 2; cases p <;> simp [ket,both,Qutrit.half,mul_left_comm]
    all_goals apply WithLp.ofLp_injective 2; simp

def device (p : Bool) : Channel Bool Q Q where
  A i := if i then common else signed p
  total x := by
    rw [Fintype.sum_bool,qnorm x]
    cases p <;> simp [signed,common,Qutrit.half_sq] <;> ring

abbrev plus := device true
abbrev minus := device false

lemma common_mem (p : Bool) : common ∈ space (device p) := Submodule.subset_span ⟨true,rfl⟩

lemma signed_mem (p : Bool) : signed p ∈ space (device p) := Submodule.subset_span ⟨false,rfl⟩

lemma rows {p : Bool} {a : Q →ₗ[ℂ] Q} (h : a ∈ space (device p)) :
    ∃ c d : ℂ, a = c • common + d • signed p := by
  obtain ⟨w,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp h
  exact ⟨w true,w false,Fintype.sum_bool _⟩

lemma half_ne : Qutrit.half (1:ℂ) ≠ 0 := by
  intro h
  have z := Qutrit.half_sq (1:ℂ)
  norm_num [h] at z

lemma survives : ket 0 1 0 ∈ level (space plus) (space minus) 1 := by
  refine ⟨Submodule.mem_top,?_⟩
  rintro ⟨⟨u,v⟩,a,b,h⟩
  obtain ⟨c,d,rfl⟩ := rows a
  obtain ⟨r,s,rfl⟩ := rows b
  have p := congrArg (fun z : Q => z.fst.fst) (h (ket 0 1 0) Submodule.mem_top)
  have q := congrArg (fun z : Q => z.snd) (h (ket 1 0 0) Submodule.mem_top)
  have pd : d = s := by simpa [common,signed,ket,both] using p
  subst s
  have e : d * Qutrit.half (1:ℂ) = -(d * Qutrit.half (1:ℂ)) := by
    simpa [common,signed,ket,both] using q
  have z : d * Qutrit.half (1:ℂ) = 0 := by linear_combination (1/2:ℂ) * e
  have l := (mul_eq_zero.mp z).resolve_right half_ne
  simp [l,common,ket,both,Qutrit.half]

lemma first_ne : level (space plus) (space minus) 1 ≠ ⊥ := by
  intro h
  have k := survives
  rw [h,Submodule.mem_bot] at k
  exact one_ne_zero (show (1:ℂ) = 0 from congrArg (fun z : Q => z.fst.snd) k)

lemma killed {x : Q} (h : x ∈ level (space plus) (space minus) 1) :
    x.snd = 0 ∧ Qutrit.half x.fst.fst = 0 := by
  have k : common x = 0 := h.2 ⟨(common,common),common_mem _,common_mem _,fun _ _ => rfl⟩
  exact ⟨congrArg (fun z : Q => z.fst.fst) k,congrArg (fun z : Q => z.fst.snd) k⟩

theorem height : HasHeight (space plus) (space minus) 2 := by
  constructor
  · apply eq_bot_iff.mpr
    intro x hx
    have eq : ∀ z ∈ level (space plus) (space minus) 1, signed true z = signed false z := by
      intro z h; simp [signed,(killed h).2]
    have k : signed true x = 0 := hx.2 ⟨(signed true,signed false),signed_mem _,signed_mem _,eq⟩
    have j : x.fst.snd = 0 := congrArg (fun z : Q => z.fst.fst) k
    obtain ⟨l,r⟩ := killed hx.1
    have q := Qutrit.half_sq x.fst.fst
    rw [r,norm_zero] at q
    change x = 0
    rw [← norm_eq_zero]
    have t := qnorm x
    rw [l,j,norm_zero] at t
    nlinarith
  · intro j hj
    by_contra! p
    exact first_ne (eq_bot_iff.mpr ((descending _ _ (show j ≤ 1 by omega)).trans_eq hj))

theorem distinct : General.channelAction plus ≠ General.channelAction minus := by
  intro e
  have z : Choi.support plus ≤ Choi.support minus := by
    rw [Choi.support,Choi.support,(Choi.matrix_eq_iff plus minus).mpr e]
  exact first_ne (Choi.common_channel_level le_rfl z)

end Quantum.QutritDevice
