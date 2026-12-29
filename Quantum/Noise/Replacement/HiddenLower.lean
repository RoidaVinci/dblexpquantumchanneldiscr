import Quantum.Examples.FlagDetector.FlagNoise
import Quantum.Adaptive.General.GeneralRate

noncomputable section
open Set Quantum.Individual Quantum.Height Quantum.Sharing Quantum.General
open scoped InnerProductSpace
namespace Quantum.Hidden
variable {E F I J H : Type} [Fintype I] [Fintype J]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  {A : Channel I E F} {B : Channel J E F} {C : ℝ} {t h : ℕ → ℝ} {n : ℕ} {p q : H → ℝ}

lemma growing (D : Data A B C) (S : Schedule A B 1 C t h) (n : ℕ) :
    t n ≤ t (n+1) ∧ overhead E C * h n / t n ≤ h (n+1) := by
  obtain ⟨κ,k,u⟩ := progress D.exclude
  have a := S.threshold n
  have w := u _ (Ioc_subset_Icc_self a)
  have b := S.update n
  rw [step,Cutoff.update_one_receiver] at b
  have z := S.cost n
  norm_num [charge] at z
  refine ⟨(le_add_of_nonneg_right (mul_nonneg k.le (sub_nonneg.mpr a.2))).trans (w.trans b),?_⟩
  exact le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (by linarith [S.positive n]) (overhead_pos D.pos).le) a.1.le) z

lemma terminal (D : Data A B C) (S : Schedule A B 1 C t h) (n : ℕ) : 1/t n ≤ h n := by
  induction n with
  | zero => exact S.start.symm.le
  | succ n ih =>
    have a := S.threshold n
    obtain ⟨u,v⟩ := growing D S n
    refine (one_div_le_one_div_of_le a.1 u).trans (ih.trans (le_trans ?_ v))
    rw [le_div_iff₀ a.1,mul_comm (h n)]
    apply mul_le_mul_of_nonneg_right _ (S.positive n).le
    exact a.2.trans (le_add_of_nonneg_right (mul_nonneg (by linarith [D.pos]) (mass_nn _)))

theorem Ideal.line (T : Ideal A B H n p q) (D : Data A B C) (S : Schedule A B 1 C t h) :
    Qubit.Line (t n) (h n) p q := by
  induction T with
  | stop T n =>
    intro x y
    exact (Qubit.terminal_line T (S.threshold n).1 x y).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (terminal D S n) (add_nonneg (sq_nonneg _) (sq_nonneg _))))
  | record T _ ih => exact instrument (fun i => ⇑(T.A i)) _ _ T.total (record_gram T) ih
  | @use K _ n p q T ih =>
    have l := device_line D.exclude D.pos D.left D.right (S.threshold n) (S.positive n).le
      T.good.1 T.good.2 ih
    have e := S.update n
    rw [step,Cutoff.update_one_receiver] at e
    intro x y
    exact (l x y).trans (add_le_add (mul_le_mul_of_nonneg_right e (by positivity))
      (mul_le_mul_of_nonneg_right (growing D S n).2
        (add_nonneg ((after_good A T.good.1).nn _) ((after_good B T.good.2).nn _))))

theorem lower (D : Data A B C) (n : ℕ) (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) :
    Adaptive.price (step A B 1) (1/costBase E C 1) (2*1-1) s n *
      (1-(step A B 1)^[n] s) ≤ clean A B n := by
  apply le_csInf (nonempty_errors A B n)
  rintro _ ⟨H,_,_,_,p,q,x,T,hx,rfl⟩
  have S := schedule D Nat.one_pos (show s ∈ Ioc (0:ℝ) 1 from ⟨hs.1,hs.2.le⟩)
  have l := T.line D S x x
  rw [inner_self_eq_norm_sq_to_K,hx] at l
  norm_num at l
  have v : (1-(step A B 1)^[n] s)/(1/Adaptive.price (step A B 1) (1/costBase E C 1)
      (2*1-1) s n) ≤ (p x+q x)/2 := by
    rw [div_le_iff₀ (S.positive n)]
    norm_num
    linarith
  simpa only [one_div,div_inv_eq_mul,mul_comm] using v

end Quantum.Hidden
