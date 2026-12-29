import Quantum.Examples.Qutrit.QutritSupport
import Quantum.Examples.Binary.Deficit

noncomputable section
open Set Real Filter Topology
namespace Quantum.Qutrit

def iter (m : ℕ) : ℕ → ℝ
  | 0 => 0
  | n+1 => gain ((iter m n)^m)

lemma iter_mem {m : ℕ} (hm : 0 < m) (n : ℕ) : iter m n ∈ Ico (0:ℝ) 1 := by
  induction n with
  | zero => simp [iter]
  | succ n ih =>
    have a := pow_nonneg ih.1 m
    have b := pow_lt_one₀ ih.1 ih.2 hm.ne'
    rw [iter,gain]
    constructor <;> nlinarith [sq_pos_of_pos (sub_pos.mpr b)]

theorem each_round {m : ℕ} (hm : 0 < m) (n : ℕ) :
    IsGreatest (attained ((iter m n)^m)) (iter m (n+1)) := by
  have h := iter_mem hm n
  exact optimum ⟨pow_nonneg h.1 m,pow_le_one₀ h.1 h.2.le⟩

theorem barrier {m : ℕ} (hm : 5 ≤ m) (n : ℕ) : iter m n < 3/4 := by
  induction n with
  | zero => norm_num [iter]
  | succ n ih =>
    have u := pow_le_pow_left₀ (iter_mem (show 0 < m by omega) n).1 ih.le m
    have v := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num) hm
    exact (gain_mono (u.trans v) (by norm_num)).trans_lt five

theorem limit_iff {m : ℕ} (hm : 0 < m) : Tendsto (iter m) atTop (𝓝 1) ↔ m ≤ 4 := by
  constructor
  · intro h
    by_contra! e
    have l := le_of_tendsto h (Eventually.of_forall fun n => (barrier e n).le)
    norm_num at l
  · intro h
    have strict : StrictMono (iter m) := by
      apply strictMono_nat_of_lt_succ
      intro n
      exact (cutoff m).mpr h _ (iter_mem hm n)
    have bd : BddAbove (Set.range (iter m)) := ⟨1,by rintro _ ⟨n,rfl⟩; exact (iter_mem hm n).2.le⟩
    let L := ⨆ n, iter m n
    have t : Tendsto (iter m) atTop (𝓝 L) := tendsto_atTop_ciSup strict.monotone bd
    have l : 0 ≤ L := (iter_mem hm 0).1.trans (le_ciSup bd 0)
    have u : L ≤ 1 := ciSup_le fun n => (iter_mem hm n).2.le
    have c : Continuous gain := by unfold gain; fun_prop
    have te : Tendsto (fun n => iter m (n+1)) atTop (𝓝 (gain (L^m))) :=
      c.continuousAt.tendsto.comp (t.pow m)
    have e := tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).mpr t) te
    rcases u.eq_or_lt with eq|lt
    · exact eq ▸ t
    · exact (((cutoff m).mpr h L ⟨l,lt⟩).ne e).elim

def evidence (m n : ℕ) := -Real.log (1-iter m n)

lemma step {m : ℕ} (hm : 0 < m) (n : ℕ) :
    |evidence m (n+1)-2*evidence m n| ≤ Real.log 2+2*Real.log m := by
  cases m with
  | zero => omega
  | succ k =>
    have h := iter_mem hm n
    obtain ⟨u,v⟩ := Memory.power_deficit h k
    have a := sub_pos.mpr h.2
    have b := a.trans_le u
    have p := Real.log_le_log a u
    have q := Real.log_le_log b v
    rw [Real.log_mul (by positivity) a.ne'] at q
    unfold evidence
    rw [iter,gain,sub_sub_cancel, Real.log_div (by positivity) (by norm_num), Real.log_pow]
    have l := Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num)
    have r := Real.log_nonneg (show 1 ≤ (k+1:ℝ) by simp)
    push_cast
    exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem sharp_scalar_rate {m : ℕ} (hm : 0 < m) (hu : m ≤ 4) :
    ∃ L : ℝ, 0 < L ∧ Tendsto (fun n => evidence m n / 2^n) atTop (𝓝 L) ∧
      ∀ n, |evidence m n-L*2^n| ≤ Real.log 2+2*Real.log m := by
  have t := (limit_iff hm).mpr hu
  have escape : Tendsto (evidence m) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [t.eventually (lt_mem_nhds (show 1-Real.exp (-b) < 1 by
      linarith [Real.exp_pos (-b)]))] with n hn
    unfold evidence
    rw [le_neg,Real.log_le_iff_le_exp (sub_pos.mpr (iter_mem hm n).2)]
    linarith
  have p := (abs_nonneg _).trans (step hm 0)
  obtain ⟨L,l,u,e⟩ := geometric_positive (by norm_num : (1:ℝ) < 2) p (step hm) escape
  refine ⟨L,l,u,fun n => ?_⟩
  simpa [show (2:ℝ)-1 = 1 by norm_num] using e n

end Quantum.Qutrit
