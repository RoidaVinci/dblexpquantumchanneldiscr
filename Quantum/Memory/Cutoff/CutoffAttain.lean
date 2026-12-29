import Quantum.Memory.Cutoff.Cutoff

noncomputable section
open Set Real Filter Topology
namespace Quantum.Cutoff

variable {g : ℝ → ℝ} {m : ℕ} {u : ℝ}

namespace Curve
variable (H : Curve g)
include H

lemma continuous_ratio : ContinuousOn (ratio g) (domain g) := by
  have pos (u) (hu : u ∈ domain g) := H.pos (show u ∈ Ico (0:ℝ) 1 from ⟨hu.1.1.le,hu.1.2⟩)
  exact (continuousOn_id.log fun _ hu => hu.1.1.ne').div
    ((H.cont.mono (fun _ hu => hu.1)).log fun u hu => (pos u hu).ne')
    (fun u hu => (Real.log_neg (pos u hu) hu.2).ne)

lemma sublevel_compact (hm : 0 < m) : IsCompact {u ∈ domain g | ratio g u ≤ m} := by
  obtain ⟨C,c,q⟩ := H.quadratic
  let K := Icc (g 0 ^ m) (1-1/(m*C))
  have sub : K ⊆ Ioo (0:ℝ) 1 := by
    intro u hu
    exact ⟨(pow_pos (H.pos (by simp : (0:ℝ) ∈ Ico 0 1)) m).trans_le hu.1,
      hu.2.trans_lt (sub_lt_self _ (by positivity))⟩
  have e : {u ∈ domain g | ratio g u ≤ m} = {u ∈ K | g u ^ m ≤ u} := by
    ext u
    constructor
    · rintro ⟨a,b⟩
      have h := (H.ratio_iff a m).mp b
      exact ⟨H.compact_bounds c q hm a.1 h,h⟩
    · rintro ⟨a,b⟩
      have h : u ∈ domain g := by
        refine ⟨sub a,?_⟩
        by_contra! v
        exact (not_le_of_gt (sub a).2) ((one_le_pow₀ v).trans b)
      exact ⟨h,(H.ratio_iff h m).mpr b⟩
  rw [e]
  exact isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.isClosed_le ((H.cont.mono sub).pow m) continuousOn_id) (fun _ a => a.1)

theorem minimum (hne : (domain g).Nonempty) :
    ∃ u ∈ domain g, ∀ x ∈ domain g, ratio g u ≤ ratio g x := by
  obtain ⟨v,hv⟩ := hne
  obtain ⟨m,hm⟩ := exists_nat_gt (ratio g v)
  have p : 0 < m := by exact_mod_cast ((zero_lt_one.trans (H.above_one hv)).trans hm)
  obtain ⟨u,hu,a⟩ := (H.sublevel_compact p).exists_isMinOn ⟨v,hv,hm.le⟩
    (H.continuous_ratio.mono (fun _ e => e.1))
  refine ⟨u,hu.1,fun x hx => ?_⟩
  rcases le_total (ratio g x) (m:ℝ) with b | b
  · exact a ⟨hx,b⟩
  · exact hu.2.trans b

theorem attained (hne : (domain g).Nonempty) :
    ∃ u ∈ domain g, cutoff g = ↑(ratio g u) ∧ 1 < ratio g u ∧
      ∀ x ∈ domain g, ratio g u ≤ ratio g x := by
  obtain ⟨u,hu,a⟩ := H.minimum hne
  refine ⟨u,hu,?_,H.above_one hu,a⟩
  have e : IsLeast (ratio g '' domain g) (ratio g u) := by
    refine ⟨⟨u,hu,rfl⟩,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact a x hx
  rw [cutoff,if_pos hne,e.csInf_eq]

theorem one_lt_cutoff : (1 : WithTop ℝ) < cutoff g := by
  by_cases h : (domain g).Nonempty
  · obtain ⟨_,_,e,a,_⟩ := H.attained h
    rw [e]
    exact WithTop.coe_lt_coe.mpr a
  · rw [cutoff,if_neg h]
    exact WithTop.coe_lt_top 1

theorem at_least_iff (m : ℕ) : cutoff g ≤ ↑(m:ℝ) ↔ ∃ u ∈ domain g, g u ^ m ≤ u := by
  by_cases h : (domain g).Nonempty
  · obtain ⟨u,hu,e,_,a⟩ := H.attained h
    rw [e,WithTop.coe_le_coe]
    constructor
    · exact fun b => ⟨u,hu,(H.ratio_iff hu m).mp b⟩
    · rintro ⟨v,hv,b⟩
      exact (a v hv).trans ((H.ratio_iff hv m).mpr b)
  · rw [cutoff,if_neg h]
    constructor
    · exact fun p => ((not_le_of_gt (WithTop.coe_lt_top _)) p).elim
    · rintro ⟨v,hv,_⟩
      exact (h ⟨v,hv⟩).elim

end Curve
end Quantum.Cutoff
