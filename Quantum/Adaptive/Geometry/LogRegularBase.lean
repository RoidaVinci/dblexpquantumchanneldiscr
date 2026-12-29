import Quantum.Adaptive.Geometry.LogRegularSteps

noncomputable section
open Real Set
namespace Quantum.Adaptive

variable {g : ℝ → ℝ} {h : ℕ} {B κ C k : ℝ}

theorem Drift.loss_initial (D : Drift g h B κ) (H : Cutoff.Curve g)
    (p : 0 < C) (zero : ∀ s ∈ Icc (0:ℝ) 1, g s - g 0 ≤ C*s)
    (s : ℝ) (hs : s ∈ Ioc (0:ℝ) (1/2)) :
    |loss (g s) - loss (g 0)| ≤ C*B*2^h*s := by
  have b : 0 < B := by linarith [D.base]
  have a : s ∈ Ico (0:ℝ) 1 := ⟨hs.1.le,by linarith [hs.2]⟩
  have z := H.mono (by simp) (Ico_subset_Icc_self a) hs.1.le
  have u : (0:ℝ) ∈ Ico 0 1 := by simp
  rw [abs_of_nonneg (sub_nonneg.mpr (loss_mono (D.step_mem u).2 (D.step_mem a).2 z))]
  calc
    _ ≤ (g s-g 0)*B/(1-s)^h := D.loss_gain_upper u a z
    _ ≤ C*s*B/(1/2)^h := div_le_div₀ (mul_nonneg (mul_nonneg p.le hs.1.le) b.le)
      (mul_le_mul_of_nonneg_right (zero s (Ico_subset_Icc_self a)) b.le) (by positivity)
      (pow_le_pow_left₀ (by norm_num) (by linarith [hs.2]) _)
    _ = _ := by rw [div_pow,one_pow]; field_simp

theorem Drift.loss_lipschitz (D : Drift g h B κ) (H : Cutoff.Curve g)
    (inc : ∀ s t : ℝ, 0 ≤ s → s < t → (g t-g s)*t ≤ t-s)
    (near : ∃ C : ℝ, 0 < C ∧ ∀ s t : ℝ, 3/4 ≤ s → s ≤ t → t < 1 → 1-s ≤ 2*(1-t) →
      g t - g s ≤ C*(t-s)*(1-t)^(h-1)) (hk : 0 < k) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ s ∈ Ico k 1, ∀ t ∈ Ico k 1,
      |loss (g s)-loss (g t)| ≤ K*|loss s-loss t| := by
  obtain ⟨C,c,q⟩ := near
  let K := max 1 (max ((h:ℝ)+4*log B) (max (2*C*B) (B*8^h/k)))
  have b : 1 ≤ K := le_max_left _ _
  have e (s : ℝ) (hs : s ∈ Ico k 1) (t : ℝ) (ht : t ∈ Ico k 1) (st : s ≤ t) :
      |loss (g t)-loss (g s)| ≤ K*|loss t-loss s| := by
    have a : s ∈ Ico (0:ℝ) 1 := ⟨hk.le.trans hs.1,hs.2⟩
    have d : t ∈ Ico (0:ℝ) 1 := ⟨hk.le.trans ht.1,ht.2⟩
    have m := H.mono (Ico_subset_Icc_self a) (Ico_subset_Icc_self d) st
    have v := sub_nonneg.mpr (loss_mono hs.2 ht.2 st)
    rw [abs_of_nonneg (sub_nonneg.mpr (loss_mono (D.step_mem a).2 (D.step_mem d).2 m)),
      abs_of_nonneg v]
    rcases le_total (2*(1-t)) (1-s) with r | r
    · exact (D.loss_far a d r).trans (mul_le_mul_of_nonneg_right
        (le_max_of_le_right (le_max_left _ _)) v)
    rcases le_total (3/4) s with j | j
    · exact (D.loss_near a d m st r c (q s t j st ht.2 r)).trans
        (mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))) v)
    rcases st.eq_or_lt with rfl | l
    · simp
    · exact (D.loss_middle a d m st hk ht.1 (by linarith) (inc s t a.1 l)).trans
        (mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_of_le_right (le_max_right _ _))) v)
  refine ⟨K,b,fun s hs t ht => ?_⟩
  rcases le_total t s with a | a
  · exact e t ht s hs a
  · rw [abs_sub_comm,abs_sub_comm (loss s)]
    exact e s hs t ht a

end Quantum.Adaptive
