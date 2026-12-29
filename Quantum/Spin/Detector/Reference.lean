import Quantum.Spin.Detector.SpinGates
import Quantum.Spin.Tensor.Words

/-! # Local conversions in the presence of a reference -/

noncomputable section
open Real Finset Quantum.Height Quantum.QutritDevice
namespace Quantum.Spin.Device

def mark : Q →ₗ[ℂ] W where
  toFun u := vec ![ket u.fst.fst 0 0,ket 0 u.fst.snd 0,ket 0 0 u.snd]
  map_add' := by
    intro x y;ext i
    fin_cases i <;> apply WithLp.ofLp_injective 2 <;> simp [vec,ket,both] <;>
      apply WithLp.ofLp_injective 2 <;> simp
  map_smul' := by
    intro z x;ext i
    fin_cases i <;> apply WithLp.ofLp_injective 2 <;> simp [vec,ket,both] <;>
      apply WithLp.ofLp_injective 2 <;> simp

def basis : Prep Q ℂ where
  c := { toFun u := u.fst.fst, map_add' := by intros;rfl, map_smul' := by intros;rfl }
  b := { toFun u := u.fst.snd, map_add' := by intros;rfl, map_smul' := by intros;rfl }
  a := { toFun u := u.snd, map_add' := by intros;rfl, map_smul' := by intros;rfl }
  mass x := qnorm x |>.symm

def place (l : Bool) : Bit →ₗ[ℂ] Q where
  toFun v := if l then ket v.snd v.fst 0 else ket v.fst 0 v.snd
  map_add' := by
    intro x y;cases l <;> apply WithLp.ofLp_injective 2 <;> simp [ket,both] <;>
      apply WithLp.ofLp_injective 2 <;> simp
  map_smul' := by
    intro z x;cases l <;> apply WithLp.ofLp_injective 2 <;> simp [ket,both] <;>
      apply WithLp.ofLp_injective 2 <;> simp

lemma placed (p l : Bool) (x : Q) : place l (letter balanced basis p l x) = (device p).A l x := by
  cases l <;> cases p <;> rfl

lemma decoded (p l : Bool) (x : Q) (j : Fin 5) :
    decode.A j (amplify ((device p).A l) (mark x)) =
      if j = (if l then 0 else 1) then letter balanced basis p l x else 0 := by
  fin_cases j <;> cases l <;> apply WithLp.ofLp_injective 2 <;>
    simp +decide [decode,extract,amplify,device,common,signed,mark,vec,Prep.A,ket,both,amp,balanced,
      Qutrit.half,sgn,letter,basis] <;> constructor <;> rfl

variable {K : Type} [Fintype K]

theorem mark_norm (x : Ref K Q) : ‖amplify mark x‖^2 = ‖x‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2 _ x]
  apply sum_congr rfl;intro i _
  change ‖mark (x i)‖^2 = _
  rw [qnorm (x i)]
  simp [mark,vec_mass,Height.mass,Fin.sum_univ_three]

theorem place_norm (l : Bool) (x : Ref K Bit) : ‖amplify (place l) x‖^2 = ‖x‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2 _ x]
  apply sum_congr rfl;intro i _
  change ‖place l (x i)‖^2 = _
  rw [WithLp.prod_norm_sq_eq_of_L2 (x i)]
  cases l <;> simp [place,add_comm]

theorem decode_norm (x : Ref K W) : ∑ j, ‖amplify (decode.A j) x‖^2 = ‖x‖^2 :=
  amplify_total decode x

def letters (p l : Bool) (x : Ref K Q) := vec (fun i => letter balanced basis p l (x i))

-- Both identities hold before any continuation, with the reference retained.
omit [Fintype K] in
theorem reversible (p l : Bool) (x : Ref K Q) :
    amplify (place l) (letters p l x) = amplify ((device p).A l) x ∧
    ∀ j, amplify (decode.A j) (amplify (amplify ((device p).A l)) (amplify mark x)) =
      if j = (if l then 0 else 1) then letters p l x else 0 := by
  constructor
  · ext i;exact placed p l (x i)
  · intro j;ext i
    by_cases e : j = (if l then 0 else 1)
    · rw [if_pos e];exact (decoded p l (x i) j).trans (if_pos e)
    · rw [if_neg e];exact (decoded p l (x i) j).trans (if_neg e)

omit [Fintype K] in
theorem with_continuation (p : Bool) (x : Ref K Q) (f : Bool → Ref K Bit → ℝ)
    (hf : ∀ l, f l 0 = 0) :
    (∑ l, ∑ j, f (decide (j ≠ (1:Fin 5)))
      (amplify (decode.A j) (amplify (amplify ((device p).A l)) (amplify mark x)))) =
    ∑ l, f l (letters p l x) := by
  apply sum_congr rfl;intro l _
  simp_rw [(reversible p l x).2]
  cases l <;> simp [Fin.sum_univ_succ,hf]

end Quantum.Spin.Device
