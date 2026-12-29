import Quantum.Adaptive.Geometry.LogRegularBase

noncomputable section
open Real Set
namespace Quantum.Adaptive

variable {g : ℝ → ℝ} {h m : ℕ} {B κ k : ℝ}

/-- The power substitution contracts log deficit, so it suffices to start
the base Lipschitz estimate at `k^m`. The first step has exponent one. -/
theorem log_regular (D : Drift g h B κ) (H : Cutoff.Curve g)
    (zero : ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Icc (0:ℝ) 1, g s - g 0 ≤ C*s)
    (inc : ∀ s t : ℝ, 0 ≤ s → s < t → (g t-g s)*t ≤ t-s)
    (near : ∃ C : ℝ, 0 < C ∧ ∀ s t : ℝ, 3/4 ≤ s → s ≤ t → t < 1 → 1-s ≤ 2*(1-t) →
      g t - g s ≤ C*(t-s)*(1-t)^(h-1)) (hm : 0 < m) (hk : 0 < k) :
    ∃ A K ν δ : ℝ, Regularity (Cutoff.update g m) k A K ν δ := by
  obtain ⟨C,c,z⟩ := zero
  obtain ⟨K,b,later⟩ := D.loss_lipschitz H inc near (pow_pos hk m)
  have p : 0 < B := by linarith [D.base]
  refine ⟨C*B*2^h,K,1,1/2,by norm_num,by positivity,by norm_num,b,?_,?_⟩
  · intro s hs
    have a : s^m ≤ s := pow_le_of_le_one hs.1.le (by linarith [hs.2]) hm.ne'
    rw [Cutoff.update,Cutoff.update,zero_pow hm.ne',Real.rpow_one]
    exact (D.loss_initial H c z _ ⟨pow_pos hs.1 _,a.trans hs.2⟩).trans
      (mul_le_mul_of_nonneg_left a (by positivity))
  · intro s hs t ht
    have u : s ∈ Ico (0:ℝ) 1 := ⟨hk.le.trans hs.1,hs.2⟩
    have v : t ∈ Ico (0:ℝ) 1 := ⟨hk.le.trans ht.1,ht.2⟩
    have a : s^m ∈ Ico (k^m) 1 := ⟨pow_le_pow_left₀ hk.le hs.1 _,(Cutoff.pow_co hm u).2⟩
    have d : t^m ∈ Ico (k^m) 1 := ⟨pow_le_pow_left₀ hk.le ht.1 _,(Cutoff.pow_co hm v).2⟩
    exact (later _ a _ d).trans (mul_le_mul_of_nonneg_left (loss_power u v hm) (by linarith))

end Quantum.Adaptive

namespace Quantum.Height
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
  {A B : Space E F} {h m : ℕ} {M κ k : ℝ}

theorem gain_regular (e : LinearMap.id ∉ crossSpan A B) (D : Adaptive.Drift (gain A B) h M κ)
    (near : ∃ C : ℝ, 0 < C ∧ ∀ s t : ℝ, 3/4 ≤ s → s ≤ t → t < 1 → 1-s ≤ 2*(1-t) →
      gain A B t - gain A B s ≤ C*(t-s)*(1-t)^(h-1)) (hm : 0 < m) (hk : 0 < k) :
    ∃ a K ν δ : ℝ, Adaptive.Regularity (Cutoff.update (gain A B) m) k a K ν δ :=
  Adaptive.log_regular D (Cutoff.of_drift D (gain_unit e) (gain_order e) (gain_cont e))
    (gain_endpoint e) (fun _ _ hs st => gain_increment e hs (hs.trans_lt st) st.le) near hm hk

end Quantum.Height
