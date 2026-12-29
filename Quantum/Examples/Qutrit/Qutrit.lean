import Quantum.Foundations.Rate

noncomputable section
open Set Filter Topology
namespace Quantum.Qutrit

def gain (s : ℝ) := 1 - (1-s)^2/2

/-- The two constraints are obtained by testing the two matching Kraus pairs. -/
structure LP (s p₀ p₁ p₂ x₀ x₁ x₂ : ℝ) : Prop where
  mass : p₀+p₁+p₂ = 1
  zero : |x₀| ≤ p₀
  one : |x₁| ≤ p₁
  two : |x₂| ≤ p₂
  first : |x₀/2+x₂| ≤ s*(p₀/2+p₂)
  second : |-x₀/2+x₁| ≤ s*(p₀/2+p₁)

lemma dual {s p₀ p₁ p₂ x₀ x₁ x₂ : ℝ} (hs : s ∈ Icc (0:ℝ) 1)
    (h : LP s p₀ p₁ p₂ x₀ x₁ x₂) : x₀+x₁+x₂ ≤ gain s := by
  obtain ⟨a,b⟩ := hs
  have A := mul_le_mul_of_nonneg_left (abs_le.mp h.first).2 (by linarith : 0 ≤ (3-s)/2)
  have B := mul_le_mul_of_nonneg_left (abs_le.mp h.second).2 (by linarith : 0 ≤ (1-s)/2)
  have u := mul_le_mul_of_nonneg_left (abs_le.mp h.one).2 (by linarith : 0 ≤ (1+s)/2)
  have v := mul_le_mul_of_nonneg_left (abs_le.mp h.two).1 (by linarith : 0 ≤ (1-s)/2)
  have m := congrArg (fun r => gain s * r) h.mass
  unfold gain at *
  linarith only [A,B,u,v,m,(abs_le.mp h.zero).2]

def p0 (s : ℝ) := (1-s)*(1+s)/2
def p1 (s : ℝ) := (1+s)^2/4
def p2 (s : ℝ) := (1-s)^2/4

lemma weights {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : 0 ≤ p0 s ∧ 0 ≤ p1 s ∧ 0 ≤ p2 s := by
  have a := hs.1
  have b : 0 ≤ 1-s := sub_nonneg.mpr hs.2
  unfold p0 p1 p2
  exact ⟨by positivity,by positivity,by positivity⟩

lemma witness {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    LP s (p0 s) (p1 s) (p2 s) (p0 s) (p1 s) (-(p2 s)) ∧ p0 s + p1 s + -(p2 s) = gain s := by
  obtain ⟨u,v,w⟩ := weights hs
  have a := hs.1
  have e : p0 s/2 + -p2 s = s*(p0 s/2 + p2 s) := by unfold p0 p2; ring
  have f : -p0 s/2 + p1 s = s*(p0 s/2 + p1 s) := by unfold p0 p1; ring
  exact ⟨⟨by unfold p0 p1 p2; ring, (abs_of_nonneg u).le, (abs_of_nonneg v).le,
    by rw [abs_neg,abs_of_nonneg w], by rw [e, abs_of_nonneg (by positivity)],
    by rw [f,abs_of_nonneg (by positivity)]⟩, by unfold p0 p1 p2 gain; ring⟩

def values (s : ℝ) := {v : ℝ | ∃ p₀ p₁ p₂ x₀ x₁ x₂ : ℝ,
  LP s p₀ p₁ p₂ x₀ x₁ x₂ ∧ x₀ + x₁ + x₂ = v}

theorem lp_optimum {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : IsGreatest (values s) (gain s) := by
  exact ⟨⟨_,_,_,_,_,_,witness hs⟩,by rintro _ ⟨_,_,_,_,_,_,h,rfl⟩; exact dual hs h⟩

/-- Division by (t-2/3)^2 gives a strictly positive linear remainder. -/
theorem four {t : ℝ} (h : t ∈ Ico (0:ℝ) 1) : t < gain (t^4) := by
  obtain ⟨a,b⟩ := h
  have r : 0 < 31/243 - 65/729*t := by linarith
  have z : 0 < 2-(1-t)*(1+t)^2*(1+t^2)^2 := by
    rw [show 2-(1-t)*(1+t)^2*(1+t^2)^2 = 31/243-65/729*t +
      (t-2/3)^2*(53/27+311/81*t+131/27*t^2+11/3*t^3+7/3*t^4+t^5) by ring]
    positivity
  unfold gain
  linarith only [mul_pos (sub_pos.mpr b) z]

theorem five : gain ((3/4:ℝ)^5) < 3/4 := by norm_num [gain]

lemma gain_mono {u v : ℝ} (e : u ≤ v) (b : v ≤ 1) : gain u ≤ gain v := by
  unfold gain
  nlinarith [sq_le_sq₀ (show 0 ≤ 1-v by linarith) (show 0 ≤ 1-u by linarith) |>.mpr
    (show 1-v ≤ 1-u by linarith)]

theorem cutoff (m : ℕ) : (∀ t ∈ Ico (0:ℝ) 1, t < gain (t^m)) ↔ m ≤ 4 := by
  constructor
  · intro h
    by_contra! e
    have u := h (3/4) ⟨by norm_num,by norm_num⟩
    exact five.not_ge (u.le.trans (gain_mono (pow_le_pow_of_le_one
      (by norm_num) (by norm_num) (show 5 ≤ m by omega)) (by norm_num)))
  · intro h t ht
    exact (four ht).trans_le (gain_mono (pow_le_pow_of_le_one ht.1 ht.2.le h)
      (pow_le_one₀ ht.1 ht.2.le))

end Quantum.Qutrit
