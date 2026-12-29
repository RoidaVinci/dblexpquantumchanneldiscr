import Quantum.Memory.Sharing.SharingAngle
import Quantum.Examples.Binary.Deficit

noncomputable section
open Finset Real Set
open scoped InnerProductSpace
open Quantum.Qubit Quantum.Memory
namespace Quantum.Sharing
lemma charge_pos {t : ℝ} (ht : 0 < t) (m : ℕ) : 0 < charge t m := by
  unfold charge; positivity

lemma final_boundary {m : ℕ} (hm : 0 < m) {e : ℝ} (he : 0 < e) :
    1/e^m ≤ charge e m*(1/e)*m := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have z : (1:ℝ) ≤ ((l+1:ℕ):ℝ) := by exact_mod_cast hm
  have w := one_le_pow₀ z (n := 2)
  unfold charge
  rw [Nat.succ_eq_add_one,Nat.add_sub_cancel,pow_succ]
  field_simp
  nlinarith [show 0 ≤ e^l * (((l+1:ℕ):ℝ)) by positivity,
    show 0 ≤ 2^(l+1) * e^l * (((l+1:ℕ):ℝ)) by positivity]

end Quantum.Sharing
