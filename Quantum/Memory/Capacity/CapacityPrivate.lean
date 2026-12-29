import Quantum.Memory.Capacity.CapacityEnvironment

noncomputable section
open Finset Filter Quantum.Sharing
open scoped Topology
namespace Quantum.Capacity

variable {A B E : Type} {d : ℕ}

def success (M : Kernel (Fin d) (Fin d)) : ℝ := (∑ i, (M i i i i).re) / d

/-- For a uniform classical label, distinguish its actual joint state with the
environment from the product of the two marginals. The observer may select any
channel and acceptance outcome after seeing the label, including a binary test. -/
def Decoupled [Fintype E] (N : Kernel (Fin d) E) (ε : ℝ) :=
  ∀ (Y : Type) (_ : Fintype Y) (T : Fin d → Kernel E Y), (∀ i, channel (T i)) →
    ∀ a : Fin d → Y,
      |(∑ i, (compose N (T i) i i (a i) (a i)).re) / d -
        (∑ j, ∑ i, (compose N (T i) j j (a i) (a i)).re) / (d:ℝ)^2| ≤ ε

theorem independent_success {M : Kernel (Fin d) (Fin d)} (h : channel M) :
    (∑ j, ∑ i, (M j j i i).re) / (d:ℝ)^2 = 1 / d := by
  have e (j : Fin d) : ∑ i, (M j j i i).re = 1 := by
    rw [← Complex.re_sum,h.2 j j,if_pos rfl,Complex.one_re]
  simp only [e,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,mul_one]
  by_cases hd : d = 0
  · simp [hd]
  · field_simp

theorem Decoupled.guess [Fintype E] {N : Kernel (Fin d) E} {ε : ℝ} (h : Decoupled N ε)
    (g : channel N) {R : Kernel E (Fin d)} (r : channel R) :
    success (compose N R) ≤ 1/d + ε := by
  have a := h (Fin d) inferInstance (fun _ => R) (fun _ => r) id
  change |success (compose N R) - (∑ j, ∑ i, (compose N R j j i i).re) / (d:ℝ)^2| ≤ ε at a
  rw [independent_success (g.compose r)] at a
  exact (sub_le_iff_le_add'.mp (le_trans (le_abs_self _) a))

variable [Fintype A] [Fintype B] {K : Kernel A B} {n : ℕ} {s ε : ℝ}

/-- Unassisted private communication. The encoder receives a classical basis
state. Secrecy is tested on the complementary output of the physical block
channel, with the encoder's local randomness kept by the sender. -/
def PrivateCode (K : Kernel A B) (n d : ℕ) (s ε : ℝ) :=
  1 ≤ d ∧ ∃ (P : Kernel (Fin d) (Word A n)) (Q : Kernel (Word B n) (Fin d)),
    channel P ∧ channel Q ∧ s = success (compose (compose P (uses K n)) Q) ∧
    ∀ (E : Type) (_ : Fintype E) (W : Word A n → Word B n → E → ℂ),
      uses K n = kraus W → Decoupled (compose P (environment W)) ε

theorem PrivateCode.bound (g : PrivateCode K n d s ε) (h : DoubleOutput K) :
    s ≤ 1/d + ε := by
  obtain ⟨_,P,Q,p,q,rfl,secret⟩ := g
  obtain ⟨t,E,_,W,R,w,r,a⟩ := (h.uses n).antidegradable
  have e := (secret E inferInstance W w).guess
    (p.compose (environment_channel (w ▸ t))) (r.compose q)
  rw [← compose_assoc,compose_assoc P (environment W) R,a] at e
  exact e

def PrivatelyAchievable (K : Kernel A B) (r : ℝ) :=
  ∃ (n d : ℕ → ℕ) (s ε : ℕ → ℝ), (∀ i, PrivateCode K (n i) (d i) (s i) (ε i)) ∧
    Tendsto n atTop atTop ∧ Tendsto s atTop (𝓝 1) ∧ Tendsto ε atTop (𝓝 0) ∧
    ∀ u < r, ∀ᶠ i in atTop, u * n i ≤ Real.log (d i)

def privateCapacity (K : Kernel A B) : ℝ := sSup (insert 0 {r | PrivatelyAchievable K r})

theorem DoubleOutput.private_eventually_one (h : DoubleOutput K) {n d : ℕ → ℕ} {s ε : ℕ → ℝ}
    (c : ∀ i, PrivateCode K (n i) (d i) (s i) (ε i))
    (hs : Tendsto s atTop (𝓝 1)) (he : Tendsto ε atTop (𝓝 0)) :
    ∀ᶠ i in atTop, d i = 1 := by
  filter_upwards [hs.eventually (lt_mem_nhds (show (3:ℝ)/4 < 1 by norm_num)),
    he.eventually (gt_mem_nhds (show (0:ℝ) < 1/4 by norm_num))] with i si ei
  have a := (c i).1
  by_contra ne
  have p : (2:ℝ) ≤ d i := by exact_mod_cast (show 2 ≤ d i by omega)
  have b := one_div_le_one_div_of_le (by norm_num) p
  linarith [(c i).bound h]

theorem DoubleOutput.private_rate_nonpos (h : DoubleOutput K) {r : ℝ} (a : PrivatelyAchievable K r) :
    r ≤ 0 := by
  obtain ⟨n,d,s,ε,c,hn,hs,he,g⟩ := a
  by_contra! hr
  have e := h.private_eventually_one c hs he
  have j := hn.eventually (eventually_ge_atTop 1)
  obtain ⟨i, ⟨di, ni⟩,p⟩ := ((e.and j).and (g (r/2) (by linarith))).exists
  rw [di,Nat.cast_one,Real.log_one] at p
  exact (not_le_of_gt (by positivity)) p

theorem DoubleOutput.zero_private_capacity (h : DoubleOutput K) : privateCapacity K = 0 := by
  apply le_antisymm
  · refine csSup_le ⟨0, Set.mem_insert _ _⟩ ?_
    rintro r (rfl | a)
    · exact le_rfl
    · exact h.private_rate_nonpos a
  · refine le_csSup ?_ (Set.mem_insert 0 {r | PrivatelyAchievable K r})
    refine ⟨0, ?_⟩
    rintro r (rfl | a)
    · exact le_rfl
    · exact h.private_rate_nonpos a

theorem Shareable.zero_private_capacity {m : ℕ} (h : Shareable m K) (hm : 2 ≤ m) :
    privateCapacity K = 0 := (h.double hm).zero_private_capacity

theorem Shareable.capacity_theorem {m : ℕ} (h : Shareable m K) (hm : 2 ≤ m) :
    Antidegradable K ∧ quantumCapacity K = 0 ∧ privateCapacity K = 0 :=
  ⟨h.antidegradable hm,h.zero_capacity hm,h.zero_private_capacity hm⟩

theorem discard_capacities (m : ℕ) (hm : 1 ≤ m) : Antidegradable (discard m) ∧
    quantumCapacity (discard m) = 0 ∧ privateCapacity (discard m) = 0 :=
  (discard_shareable m).capacity_theorem (by omega)

/-- The three-dimensional symmetric input and one-qubit output of Eq. (C4) for m = 2. -/
theorem two_receiver_memory : Module.finrank ℂ (symmetric 2) = 3 ∧ Shareable 2 (discard 1) ∧
    Antidegradable (discard 1) ∧ quantumCapacity (discard 1) = 0 ∧ privateCapacity (discard 1) = 0 :=
  ⟨symmetric_dimension 2,discard_shareable 1,discard_capacities 1 le_rfl⟩

end Quantum.Capacity
