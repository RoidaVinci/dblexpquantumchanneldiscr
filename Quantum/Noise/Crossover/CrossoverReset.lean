import Quantum.Noise.Crossover.CrossoverBinomial

noncomputable section
open Real Set Filter Topology Quantum.Memory.Experiment.Reset
namespace Quantum.Crossover

/-- Conditional risk profiles for independent replacements. A fixed replacement
pattern can be simulated on the ideal device. Complete replacement gives no information. -/
structure DeviceModel (m : ℕ) (B : Set Risk) : Prop where
  possible : B.Nonempty
  prob : ∀ f ∈ B, valid f
  simulate : ∀ f ∈ B, ∀ l : List Bool, l.length = m → ∃ g ∈ B, average 0 m g = f l
  erased : ∀ f ∈ B, f (List.replicate m true) = 1/2

theorem DeviceModel.reset {m : ℕ} {B : Set Risk} (M : DeviceModel m B) {u : ℝ}
    (hu : u ∈ Icc (0:ℝ) 1) :
    max (optimal B m 0) (u^m/2) ≤ optimal B m u ∧
    optimal B m u ≤ optimal B m 0 + m*u := by
  have lower {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) {f : Risk} (hf : f ∈ B) :
      optimal B m v ≤ average v m f := by
    refine csInf_le ⟨0,?_⟩ ⟨f,hf,rfl⟩
    rintro _ ⟨g,hg,rfl⟩
    exact (between hv m (f:=g) (fun l _ => M.prob g hg l)).1
  constructor
  · refine le_csInf (M.possible.image _) ?_
    rintro _ ⟨f,hf,rfl⟩
    apply max_le
    · apply (between hu m (b:=1) (f:=f) ?_).1
      intro l hl
      obtain ⟨g,hg,eq⟩ := M.simulate f hf l hl
      exact ⟨(lower (by simp : (0:ℝ) ∈ Icc (0:ℝ) 1) hg).trans_eq eq,(M.prob f hf l).2⟩
    · simpa [M.erased f hf,div_eq_mul_inv] using (comparison hu m (M.prob f hf)).1
  · rw [← sub_le_iff_le_add]
    refine le_csInf (M.possible.image _) ?_
    rintro _ ⟨f,hf,rfl⟩
    exact sub_le_iff_le_add.mpr ((lower hu hf).trans (comparison hu m (M.prob f hf)).2)

/-- Given the replacement locations, a strategy can be simulated by a strategy
using only the surviving calls. This yields the binomial bound for the infimum. -/
theorem DeviceModel.binomial {m : ℕ} {B : Set Risk} (M : DeviceModel m B) {u : ℝ}
    (hu : u ∈ Icc (0:ℝ) 1) {I : ℕ → Set ℝ} (bounded : ∀ j, BddBelow (I j))
    (sim : ∀ f ∈ B, ∀ l : List Bool, l.length = m → f l ∈ I (surviving l))
    (ideal : optimal B m 0 = sInf (I m)) :
    expectation u m (fun j => sInf (I j)) ≤ optimal B m u ∧
    optimal B m u ≤ sInf (I m) + m*u := by
  refine ⟨le_csInf (M.possible.image _) ?_,by rw [← ideal]; exact (M.reset hu).2⟩
  rintro _ ⟨f,hf,rfl⟩
  exact expectation_le hu m _ f (fun l hl => csInf_le (bounded _) (sim f hf l hl))

end Quantum.Crossover
