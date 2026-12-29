import Quantum.Adaptive.Rates.CrossoverStability

noncomputable section
open Real Set
namespace Quantum.Adaptive

/-- Half of the propagated slope. In the discrimination Letter the multiplier is
`μ/2` and the power is one. -/
def price (g : ℝ → ℝ) (k : ℝ) (m : ℕ) (s : ℝ) : ℕ → ℝ
  | 0 => s
  | n+1 => k * (g^[n] s)^m * price g k m s n

variable {g : ℝ → ℝ} {h m : ℕ} {B κ k s b δ C : ℝ}

theorem price_lower (D : Drift g h B κ) (hs : s ∈ Ioo (0:ℝ) 1)
    (hb : 0 < b) (hk : b ≤ k) (hκ : b ≤ k * κ^m) (n : ℕ) :
    b^n * s^(m+1) ≤ price g k m s n := by
  have p := hs.1
  have q := hb.trans_le hk
  induction n with
  | zero =>
    rw [price,pow_zero,one_mul,pow_succ]
    exact mul_le_of_le_one_left p.le (pow_le_one₀ p.le hs.2.le)
  | succ n ih =>
    rw [price,pow_succ',mul_assoc]
    cases n with
    | zero =>
      rw [price,pow_zero,one_mul,pow_succ,Function.iterate_zero_apply,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk (by positivity)) p.le
    | succ n =>
      have u : κ ≤ g^[n+1] s := by
        rw [Function.iterate_succ_apply']
        exact D.bottom (D.iter_mem ⟨p.le,hs.2⟩ n)
      have v := hκ.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ D.gain.le u m) q.le)
      exact (mul_le_mul_of_nonneg_left ih hb.le).trans
        (mul_le_mul_of_nonneg_right v ((by positivity : 0 ≤ b^(n+1)*s^(m+1)).trans ih))

lemma exponent_cost (hδ : δ ∈ Ioo (0:ℝ) 1) (hC : 0 ≤ C) (hb : b ∈ Ioc (0:ℝ) 1)
    (m : ℕ) : ∃ J : ℝ, 0 ≤ J ∧ ∀ n : ℕ,
    exp (-J * (n+1:ℝ)) ≤ b^n * (seed δ C n)^(m+1) := by
  have x := hδ.1
  have y := hb.1
  have d := Real.log_nonpos x.le hδ.2.le
  have f := Real.log_nonpos y.le hb.2
  let J := -log b + ((m+1:ℕ):ℝ) * (C - log δ)
  refine ⟨J,add_nonneg (neg_nonneg.mpr f) (mul_nonneg (by positivity) (by linarith)),?_⟩
  intro n
  unfold seed
  rw [← Real.le_log_iff_exp_le (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow,Real.log_mul x.ne' (by positivity),Real.log_exp]
  have a := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (m+1)) hC
  have z := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℝ) (m+1)) d
  unfold J
  linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℝ) n) z]

theorem slope_cost (D : Drift g h B κ) (hk : 0 < k) (hδ : δ ∈ Ioo (0:ℝ) 1)
    (hC : 0 ≤ C) (m : ℕ) : ∃ J : ℝ, 0 ≤ J ∧ ∀ n : ℕ,
    exp (-J * (n+1:ℝ)) ≤ price g k m (seed δ C n) n := by
  let b := min 1 (min k (k * κ^m))
  have t := D.gain
  have a : b ∈ Ioc (0:ℝ) 1 := ⟨by unfold b; positivity,min_le_left _ _⟩
  obtain ⟨J,hJ,u⟩ := exponent_cost hδ hC a m
  refine ⟨J,hJ,fun n => (u n).trans ?_⟩
  have s := seed_mem hδ hC n
  exact price_lower D ⟨s.1,s.2.trans_lt hδ.2⟩ a.1
    ((min_le_right _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans (min_le_right _ _)) n

end Quantum.Adaptive
