import Quantum.Spin.TwoCalls.Backup
import Quantum.Examples.Qutrit.QutritDevice

/-! # A repeated squaring protocol and its leading coefficient -/

noncomputable section
open Real Set Filter Topology
namespace Quantum.Spin

def Z (n : ℕ) : ℝ := 1/((2:ℝ)^(2^n:ℕ)-1)

theorem Zpos (n : ℕ) : 0 < Z n := by
  exact one_div_pos.mpr (sub_pos.mpr (one_lt_pow₀ (by norm_num) (by positivity)))

theorem Zstep (n : ℕ) : Z (n+1) = (Z n)^2/(1+2*Z n) := by
  unfold Z
  rw [pow_succ 2 n,pow_mul]
  have h : (1:ℝ) < 2^(2^n:ℕ) := one_lt_pow₀ (by norm_num) (by positivity)
  have u := sub_pos.mpr h
  have v : (0:ℝ) < (2^(2^n:ℕ))^2-1 := by nlinarith
  have w : (0:ℝ) < 1+2*(1/(2^(2^n:ℕ)-1)) := by positivity
  field_simp
  ring

theorem Zvalues : Z 4 = 1/65535 ∧ Z 5 = 1/4294967295 := by norm_num [Z]

/-- The simple policy needs no angle functions. When the two masses
are p and Z(n)*p it produces a zero-error continuation. -/
theorem simple (n : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    Play balanced n p 0 (p*Z n) ∧ Play balanced n p (p*Z n) 0 := by
  induction n generalizing p with
  | zero =>
    rw [show Z 0=1 by norm_num [Z],mul_one]
    exact ⟨by simpa [Real.sq_sqrt hp] using Play.read (D:=balanced) hp (le_refl (0:ℝ)),
      by simpa using Play.read (D:=balanced) hp hp⟩
  | succ n ih =>
    have z := Zpos n
    let b := p/(1+2*Z n)
    let c := 2*b*Z n
    have hb : 0 ≤ b := by unfold b; positivity
    have hc : 0 ≤ c := by unfold c; positivity
    have cb : c+b = p := by unfold c b;field_simp;ring
    have tz : balanced.t*c = b*Z n := by unfold c;simp [balanced];ring
    have rz : balanced.r*c*Z n = p*Z (n+1) := by
      rw [Zstep];unfold c b;simp only [balanced];ring
    obtain ⟨u,v⟩ := ih (mul_nonneg balanced.hr.le hc)
    have w := (ih hb).2
    rw [← tz] at w
    rw [rz] at u v
    exact ⟨by simpa only [add_zero] using Play.step hc hb le_rfl cb u w,
      by simpa only [add_zero] using Play.step hc hb (mul_nonneg hp (Zpos _).le) cb v w⟩

theorem square_bound (n : ℕ) : 0 < Circuit.optimum balanced n ∧
    Circuit.optimum balanced n ≤ 1/(2*((2:ℝ)^(2^n:ℕ)-1)) := by
  have P := (simple n zero_le_one).1
  rw [one_mul] at P
  have h := (exact_optimum balanced n).1.2 (show ∃ u, Run balanced n 1 0 (Z n) u from ⟨0,P.run⟩)
  exact ⟨half_pos (sheet balanced n).pos,(div_le_div_of_nonneg_right h (by norm_num : (0:ℝ)≤2)).trans_eq
    (by simp only [Z, div_eq_mul_inv, mul_inv_rev]; ring)⟩

theorem deficit (n : ℕ) : 1-Qutrit.iter 1 n = 2/((2:ℝ)^(2^n:ℕ)) := by
  induction n with
  | zero => norm_num [Qutrit.iter]
  | succ n ih => rw [Qutrit.iter,pow_one,Qutrit.gain,sub_sub_cancel,ih,pow_succ 2 n,pow_mul];ring

lemma evidence_eq (n : ℕ) : Qutrit.evidence 1 n = log 2 * 2^n - log 2 := by
  rw [Qutrit.evidence,deficit,Real.log_div (by norm_num) (by positivity),Real.log_pow]
  push_cast;ring

theorem exact_coefficient : Rate (Physical.optimum QutritDevice.plus QutritDevice.minus 1) 2 (log 2) := by
  obtain ⟨L,_,lim',_,h,_⟩ := QutritDevice.fast (m:=1) (by decide) (by decide)
  have lim : Tendsto (fun n : ℕ => Qutrit.evidence 1 n / 2^n) atTop (𝓝 (log 2)) := by
    have r : Tendsto (fun n : ℕ => (2:ℝ)^n) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    have a := tendsto_const_nhds (x:=log 2) (f:=atTop (α:=ℕ))
    have b := a.sub (a.div_atTop r)
    rw [sub_zero] at b
    refine b.congr' (Eventually.of_forall fun n => ?_)
    change log 2 - log 2 / 2^n = Qutrit.evidence 1 n / 2^n
    rw [evidence_eq];field_simp
  rwa [← tendsto_nhds_unique lim' lim]

end Quantum.Spin
