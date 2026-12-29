import Quantum.Memory.Capacity.CapacityUses

noncomputable section
open Filter Quantum.Sharing
open scoped Topology
namespace Quantum.Capacity

variable {A B : Type} [Fintype A] [Fintype B] {K : Kernel A B}

/-- A single unassisted entanglement-transmission code with block length `n`,
message dimension `d` and squared entanglement fidelity `f`. -/
def Code (K : Kernel A B) (n d : ℕ) (f : ℝ) :=
  1 ≤ d ∧ ∃ (P : Kernel (Fin d) (Word A n)) (Q : Kernel (Word B n) (Fin d)),
    channel P ∧ channel Q ∧ f = fidelity (compose (compose P (uses K n)) Q)

/-- The asymptotic rate is in nats per channel use. Arbitrary sequences of
block lengths tending to infinity are allowed, with a liminf rate condition. -/
def Achievable (K : Kernel A B) (r : ℝ) :=
  ∃ (n d : ℕ → ℕ) (f : ℕ → ℝ), (∀ i, Code K (n i) (d i) (f i)) ∧
    Tendsto n atTop atTop ∧ Tendsto f atTop (𝓝 1) ∧
    ∀ s < r, ∀ᶠ i in atTop, s * n i ≤ Real.log (d i)

def quantumCapacity (K : Kernel A B) : ℝ := sSup (insert 0 {r | Achievable K r})

theorem Code.bound {n d : ℕ} {f : ℝ} (g : Code K n d f) (h : DoubleOutput K) :
    f ≤ ((d:ℝ)+1)/(2*d) := by
  obtain ⟨hd,P,Q,p,q,rfl⟩ := g
  simpa using no_cloning (h.coded p q) (by rw [Fintype.card_fin]; omega)

theorem Code.gap {n d : ℕ} {f : ℝ} (g : Code K n d f) (h : DoubleOutput K) (hd : 2 ≤ d) :
    f ≤ 3/4 := by
  obtain ⟨_,P,Q,p,q,rfl⟩ := g
  exact no_cloning_gap (h.coded p q) (by simpa using hd)

theorem DoubleOutput.eventually_one (h : DoubleOutput K) {n d : ℕ → ℕ} {f : ℕ → ℝ}
    (c : ∀ i, Code K (n i) (d i) (f i)) (hf : Tendsto f atTop (𝓝 1)) :
    ∀ᶠ i in atTop, d i = 1 := by
  filter_upwards [hf.eventually (lt_mem_nhds (show (3:ℝ)/4 < 1 by norm_num))] with i hi
  have a := (c i).1
  by_contra ne
  exact (not_le_of_gt hi) ((c i).gap h (by omega))

theorem DoubleOutput.rate_nonpos (h : DoubleOutput K) {r : ℝ} (a : Achievable K r) : r ≤ 0 := by
  obtain ⟨n,d,f,c,hn,hf,g⟩ := a
  by_contra! hr
  have e := h.eventually_one c hf
  have j := hn.eventually (eventually_ge_atTop 1)
  obtain ⟨i, ⟨di, ni⟩,p⟩ := ((e.and j).and (g (r/2) (by linarith))).exists
  rw [di,Nat.cast_one,Real.log_one] at p
  exact (not_le_of_gt (by positivity)) p

theorem DoubleOutput.zero_capacity (h : DoubleOutput K) : quantumCapacity K = 0 := by
  apply le_antisymm
  · refine csSup_le ⟨0, Set.mem_insert _ _⟩ ?_
    rintro r (rfl | a)
    · exact le_rfl
    · exact h.rate_nonpos a
  · refine le_csSup ?_ (Set.mem_insert 0 {r | Achievable K r})
    refine ⟨0, ?_⟩
    rintro r (rfl | a)
    · exact le_rfl
    · exact h.rate_nonpos a

theorem Shareable.zero_capacity {m : ℕ} (h : Shareable m K) (hm : 2 ≤ m) :
    quantumCapacity K = 0 := (h.double hm).zero_capacity

end Quantum.Capacity
