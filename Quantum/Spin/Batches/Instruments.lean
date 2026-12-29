import Quantum.Spin.Batches.Error
import Quantum.Adaptive.Records.ContinuousIntegral

/-! # Measured instruments and their conditional costs -/

noncomputable section
open Real Finset Set MeasureTheory Filter
namespace Quantum.Spin.Batch

lemma Block.rescale {I J : Type} [Fintype I] [Fintype J] {b : ℕ} {c a : I → ℕ} {k : J → ℕ}
    {x y : I → ℝ} {p m : J → ℝ} (h : Block b c a k x y p m) {r : ℝ} (hr : 0 ≤ r) :
    Block b c a k (fun i => r*x i) (fun i => r*y i) (fun j => r*p j) (fun j => r*m j) := by
  refine ⟨h.cols,h.rows,fun i => mul_nonneg hr (h.xpos i),fun i => mul_nonneg hr (h.ypos i),?_,?_⟩
  · intro n
    simp only [← mul_sub,mul_left_comm _ r,← mul_sum,h.signed]
  · intro n
    simp only [← mul_add,mul_left_comm _ r,← mul_sum,h.mass]

variable {allowed : List ℕ → Prop} {p m e r : ℝ}

theorem Test.rescale {P : Price} (h : Test P allowed p m e) (hr : 0 ≤ r) :
    Test P allowed (r*p) (r*m) (r*e) := by
  induction h with
  | stop ok hm he l =>
    exact .stop ok (mul_nonneg hr hm) (mul_nonneg hr he) (by linarith only [mul_le_mul_of_nonneg_left l hr])
  | sum _ _ ih jh => simp only [mul_add];exact .sum ih jh
  | call blk _ ih => simp only [mul_sum];exact .call (blk.rescale hr) ih

theorem Errors.rescale (h : Errors allowed p m e) (hr : 0 ≤ r) : Errors allowed (r*p) (r*m) (r*e) := by
  induction h with
  | stop ok hp hm l =>
    refine .stop ok (mul_nonneg hr hp) (mul_nonneg hr hm) ?_
    rw [sqrt_mul hr,sqrt_mul hr,← mul_sub,mul_pow,sq_sqrt hr]
    exact mul_le_mul_of_nonneg_left l hr
  | sum _ _ ih jh => simp only [mul_add];exact .sum ih jh
  | call blk _ ih => simp only [mul_sum];exact .call (blk.rescale hr) ih

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

theorem integrate (P : ℝ → ℝ → ℝ → Prop)
    (plus : ∀ {a b c d e f}, P a b c → P d e f → P (a+d) (b+e) (c+f))
    (mult : ∀ {a b c r}, P a b c → 0 ≤ r → P (r*a) (r*b) (r*c))
    {x y z : Ω → ℝ} (hx : Integrable x μ) (hy : Integrable y μ) (hz : Integrable z μ)
    {S : Set Ω} (good : ∀ᵐ i ∂μ, i ∈ S) (ne : S.Nonempty) (step : ∀ i ∈ S, P (x i) (y i) (z i)) :
    P (∫ i, x i ∂μ) (∫ i, y i ∂μ) (∫ i, z i ∂μ) := by
  classical
  let f (i : Ω) := (x i,y i,z i)
  have hi : Integrable f μ := hx.prodMk (hy.prodMk hz)
  obtain ⟨I,_,w,t,pos,mem,eq⟩ := Quadrature.integral_mem hi good
  let Q (v : ℝ × ℝ × ℝ) := P v.1 v.2.1 v.2.2
  have closure (u : Finset I) : Q (∑ i ∈ u, w i • f (t i)) := by
    induction u using Finset.induction_on with
    | empty =>
      obtain ⟨i,si⟩ := ne
      simpa [Q] using mult (step i si) (le_refl (0:ℝ))
    | @insert i u h ih =>
      rw [sum_insert h]
      exact plus (mult (step (t i) (mem i)) (pos i)) ih
  have k := closure univ
  rw [eq] at k
  unfold Q at k
  rw [fst_integral hi,snd_integral hi,fst_integral hi.snd,snd_integral hi.snd] at k
  exact k

end Quantum.Spin.Batch
