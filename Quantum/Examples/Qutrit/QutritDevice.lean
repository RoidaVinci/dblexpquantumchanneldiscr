import Quantum.Examples.Qutrit.QutritDeviceBridge
import Quantum.Examples.Qutrit.QutritDevicePeak

noncomputable section
open Set Filter Topology Quantum.Height Quantum.Cutoff
namespace Quantum.QutritDevice

variable {m : ℕ}

lemma iter_eq (hm : 0 < m) (n : ℕ) :
    (General.step plus minus m)^[n] 0 = Qutrit.iter m n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,General.step,update,
      curve_eq (pow_cc m (Ico_subset_Icc_self (Qutrit.iter_mem hm n))),Qutrit.iter]

theorem exact_max (hm : 0 < m) (n : ℕ) :
    IsGreatest (Physical.overlaps plus minus m n) (Qutrit.iter m n) := by
  rw [← iter_eq hm]
  exact Physical.exact_max excludes hm n

theorem imperfect (hm : 0 < m) (n : ℕ) : 0 ∉ Physical.risks plus minus m n := by
  rw [Physical.perfect_iff excludes hm n,iter_eq hm]
  exact (Qutrit.iter_mem hm n).2.ne

theorem cutoff_iff (hm : 0 < m) : (m:ℝ) < cutoff (General.curve plus minus) ↔ m ≤ 4 := by
  have G : Curve (General.curve plus minus) := finite_curve (d:=1) excludes height (by decide)
  have eq : (fun n : ℕ => (update (General.curve plus minus) m)^[n] 0) = Qutrit.iter m :=
    funext (iter_eq hm)
  rw [← G.limit_iff hm,eq,Qutrit.limit_iff hm]

theorem cutoff_interval : (4 : WithTop ℝ) < cutoff (General.curve plus minus) ∧
    cutoff (General.curve plus minus) < (5 : WithTop ℝ) := by
  have G : Curve (General.curve plus minus) := finite_curve (d:=1) excludes height (by decide)
  constructor
  · simpa using (cutoff_iff (m:=4) (by decide)).mpr le_rfl
  let x : ℝ := (3/4:ℝ)^5
  have h : x ∈ Ioo (0:ℝ) 1 := by norm_num [x]
  have k : General.curve plus minus x < 3/4 := by
    rw [curve_eq (Ioo_subset_Icc_self h)]
    exact Qutrit.five
  have a : x ∈ domain (General.curve plus minus) := ⟨h,k.trans (by norm_num)⟩
  obtain ⟨v,_,e,_,p⟩ := G.attained ⟨x,a⟩
  rw [e,show (5 : WithTop ℝ) = ↑((5:ℕ):ℝ) by norm_num,WithTop.coe_lt_coe]
  apply (p x a).trans_lt
  have b := G.pos (Ioo_subset_Ico_self h)
  rw [ratio,div_lt_iff_of_neg (Real.log_neg b a.2),← Real.log_pow]
  exact Real.log_lt_log (pow_pos b 5) (pow_lt_pow_left₀ k b.le (by decide : (5:ℕ) ≠ 0))

/-- The physical optimum and the general support-tree optimum have the same leading
constant, explicitly determined by the scalar qutrit recurrence. -/
theorem fast (hm : 0 < m) (hu : m ≤ 4) :
    ∃ L : ℝ, 0 < L ∧ Tendsto (fun n => Qutrit.evidence m n / 2^n) atTop (𝓝 L) ∧
      (∀ n, |Qutrit.evidence m n - L*2^n| ≤ Real.log 2 + 2*Real.log m) ∧
      Rate (Physical.optimum plus minus m) 2 L ∧ Rate (General.optimum plus minus m) 2 L := by
  obtain ⟨L,l,t,r,u⟩ := Physical.sharp_rate (d:=1) excludes height (by decide) hm
    ((cutoff_iff hm).mpr hu)
  norm_num at t r u
  have lim : Tendsto (fun n => Qutrit.evidence m n / 2^n) atTop (𝓝 L) := by
    simpa only [iter_eq hm,Adaptive.loss,Qutrit.evidence] using t
  obtain ⟨M,_,v,w⟩ := Qutrit.sharp_scalar_rate hm hu
  have eq := tendsto_nhds_unique lim v
  subst M
  exact ⟨L,l,lim,w,r,u⟩

theorem slow (hm : 5 ≤ m) : General.Exponential (Physical.optimum plus minus m) := by
  have p : 0 < m := by omega
  apply Physical.threshold_exponential distinct excludes first_ne p
  exact le_of_not_gt (fun h => (show ¬ m ≤ 4 by omega) ((cutoff_iff p).mp h))

/-- `FixedSymmetric` takes the receiver count minus one as its memory index. -/
theorem fixed_fast (hu : m+1 ≤ 4) :
    ∃ (p : ℕ → ℝ) (L : ℝ), (∀ n, p n ∈ FixedSymmetric.risks plus minus m n) ∧
      0 < L ∧ Rate p 2 L ∧ Rate (Physical.optimum plus minus (m+1)) 2 L := by
  obtain ⟨p,L,hp,l,t,r,_⟩ := FixedSymmetric.sharp_rate (d:=1) (m:=m) excludes height
    (by decide) ((cutoff_iff (Nat.succ_pos m)).mpr hu)
  obtain ⟨M,_,v,u,_⟩ := Physical.sharp_rate (d:=1) excludes height (by decide) (Nat.succ_pos m)
    ((cutoff_iff (Nat.succ_pos m)).mpr hu)
  have eq := tendsto_nhds_unique t v
  subst M
  norm_num at r u
  exact ⟨p,L,hp,l,r,u⟩

theorem four_vs_five : ∃ L : ℝ, 0 < L ∧ Rate (Physical.optimum plus minus 4) 2 L ∧
    General.Exponential (Physical.optimum plus minus 5) := by
  obtain ⟨L,l,_,_,r,_⟩ := fast (m:=4) (by decide) le_rfl
  exact ⟨L,l,r,slow le_rfl⟩

end Quantum.QutritDevice
