import Quantum.Spin.Capacity.RandomCodes
import Quantum.Spin.Memory.RepeatedTest

/-! # The capacity formula for the qubit and the padded channel -/

/-! ## Coding Rate -/

noncomputable section
open Quantum.Sharing Quantum.Capacity Finset Real Filter Set
open scoped Topology
namespace Quantum.Spin.Coding
variable {p r : ℝ}

def dim (r : ℝ) (n : ℕ) := ⌊exp (r*n)⌋₊

lemma dim_pos (hr : 0 < r) (n : ℕ) : 0 < dim r n :=
  Nat.floor_pos.mpr (Real.one_le_exp_iff.mpr (by positivity))

lemma rounding (hr : 0 < r) (n : ℕ) : r*n ≤ log 2 + log (dim r n) := by
  have a : 1 ≤ (dim r n:ℝ) := by exact_mod_cast (show 1 ≤ dim r n from dim_pos hr n)
  rw [← log_mul (by norm_num) (by linarith),← Real.exp_le_exp,exp_log (by positivity)]
  have h : exp (r*n) < (dim r n:ℝ) + 1 := Nat.lt_floor_add_one _
  linarith

theorem achieve (hp : p ∈ Ioo (0:ℝ) 1) (hr : 0 < r) (hl : r < limit p) :
    Achievable (shifted p) r := by
  let δ := (limit p-r)/2
  have hd : 0 < δ := by unfold δ;linarith
  have b (n : ℕ) : (dim r n:ℝ)*((typical p δ n).card:ℝ)/2^n ≤ exp (-(n:ℝ)*δ) := by
    rw [div_le_iff₀ (by positivity)]
    refine (mul_le_mul (Nat.floor_le (exp_pos (r*n)).le) (typical_size hp δ n)
      (by positivity) (by positivity)).trans ?_
    have two : (2:ℝ)^n = exp (n*log 2) := by rw [Real.exp_nat_mul,exp_log (by norm_num)]
    rw [two,← Real.exp_add,← Real.exp_add]
    apply le_of_eq
    congr 1
    unfold δ limit
    ring
  choose f c lo hi using fun i : ℕ => finite_code hp (dim_pos hr (i+1)) hd (Nat.succ_pos i)
  have hn : Tendsto (fun i : ℕ => i+1) atTop atTop := tendsto_atTop_mono (fun i => Nat.le_succ i) tendsto_id
  refine ⟨fun i => i+1,fun i => dim r (i+1),f,c,hn,?_,?_⟩
  · have a := (tendsto_const_nhds (x:=(1:ℝ)) |>.sub (tail_vanish p δ)).sub
      ((small hd).const_mul 2)
    rw [mul_zero,sub_zero,sub_zero] at a
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le (a.comp hn) tendsto_const_nhds
      (fun i => (sub_le_sub_left (mul_le_mul_of_nonneg_left (b (i+1)) (by norm_num : (0:ℝ)≤2)) _).trans
        (lo i)) hi
  · intro s hs
    have h := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp hn
    filter_upwards [h.eventually (eventually_ge_atTop (log 2/(r-s)))] with i hi'
    have g : log 2 ≤ (((i+1:ℕ):ℝ))*(r-s) := (div_le_iff₀ (sub_pos.mpr hs)).mp hi'
    linarith only [g,rounding hr (i+1)]

theorem shifted_capacity (hp : p ∈ Ioo (0:ℝ) 1) : quantumCapacity (shifted p) = limit p := by
  let S : Set ℝ := insert 0 {r | Achievable (shifted p) r}
  have h0 : (0:ℝ) ∈ S := Or.inl rfl
  have a : ∀ r ∈ S, r ≤ limit p := by
    rintro r (rfl|hr)
    · exact nonnegative hp
    · exact upper hp hr
  have b : BddAbove S := ⟨limit p,fun _ => a _⟩
  refine le_antisymm (csSup_le ⟨0,h0⟩ a) ?_
  change limit p ≤ sSup S
  by_contra! h
  obtain ⟨r,hr,hl⟩ := exists_between h
  have m : r ∈ S := Or.inr (achieve hp (lt_of_le_of_lt (le_csSup b h0) hr) hl)
  exact (not_lt.mpr (le_csSup b m)) hr

/-- Unassisted capacity in qubits per use, from the entanglement transmission definition. -/
theorem phase_capacity (hp : p ∈ Ioo (0:ℝ) 1) :
    quantumCapacity (phase p) / log 2 = Phase.rate p := by
  rw [basis_capacity,shifted_capacity hp]
  unfold limit entropy Phase.rate
  have h := Real.log_pos (by norm_num : (1:ℝ)<2)
  field_simp
  ring

end Quantum.Spin.Coding

end

/-! ## Coding Memory -/

noncomputable section
open Quantum.Sharing Quantum.Capacity Finset Real Set
open scoped ComplexConjugate
namespace Quantum.Spin.Coding
variable {p : ℝ}

theorem phase_channel (hp : p ∈ Ioo (0:ℝ) 1) : channel (phase p) := by
  let w (i x e : Bool) := Phase.coeff x (if e then Phase.flip (Phase.ket i) else Phase.ket i)
  refine ⟨⟨Bool,inferInstance,fun i x e => (↑(√(prob p e)):ℂ)*w i x e,?_⟩,?_⟩
  · funext i j x y
    unfold phase mix kraus
    apply sum_congr rfl;intro e _
    have a : (↑(√(prob p e)):ℂ)^2 = ↑(prob p e) := by
      rw [← Complex.ofReal_pow,Real.sq_sqrt (weightpos hp e).le]
    simp only [atom,kraus,Fintype.sum_unique,map_mul,Complex.conj_ofReal,w]
    rw [← a];ring
  · intro i j
    cases i <;> cases j <;>
      simp [phase,mix,atom,kraus,prob,Phase.coeff,Phase.ket,Phase.flip,both]

def discard : Kernel (Option Bool) Bool := route (fun i => i.getD true) Option.isSome
def includeBit : Kernel Bool (Option Bool) := route some (fun _ => ())
def padded (p : ℝ) := compose discard (phase p)

theorem discard_channel : channel discard := by
  apply route_channel
  intro i j; cases i <;> cases j <;> simp

theorem include_channel : channel includeBit := route_channel _ _ (fun _ _ h _ => Option.some.inj h)

theorem restore : compose includeBit discard = identity Bool := by
  funext i j x y
  rw [includeBit,after_route]
  by_cases a : i=x <;> by_cases b : j=y <;> simp [discard,route,identity,kraus,a,b]

-- The additional basis vector is sent to the first qubit basis state on a separate Kraus branch.
def threeKet : Option Bool → Phase.Three
  | none => WithLp.toLp 2 (0,1)
  | some i => Phase.embed (Phase.ket i)

theorem reset_matrix : discard = kraus (fun i x j => Phase.coeff x (Phase.reset.A j (threeKet i))) := by
  have w (i : Option Bool) (x k : Bool) : Phase.coeff x (Phase.reset.A k (threeKet i)) =
      if i.getD true = x ∧ i.isSome = k then 1 else 0 := by
    rcases i with _|(_|_) <;> cases x <;> cases k <;> rfl
  funext i j x y
  simp only [kraus,w]
  rcases i with _|(_|_) <;> rcases j with _|(_|_) <;> cases x <;> cases y <;>
    simp [discard,route]

theorem simulate (p : ℝ) : Sim (padded p) (phase p) ∧ Sim (phase p) (padded p) := by
  constructor
  · exact ⟨discard,identity Bool,discard_channel,identity_channel _,(compose_identity _).symm⟩
  · refine ⟨includeBit,identity Bool,include_channel,identity_channel _,?_⟩
    rw [compose_identity,padded,← compose_assoc,restore,id_left]

theorem padded_capacity (hp : p ∈ Ioo (0:ℝ) 1) :
    quantumCapacity (padded p) / log 2 = Phase.rate p := by
  rw [capacity_eq (simulate p).1 (simulate p).2,phase_capacity hp]

theorem near_perfect {ε : ℝ} (he : 0 < ε) :
    ∃ p ∈ Ioo (0:ℝ) (1/2), channel (phase p) ∧ channel (padded p) ∧
      1-ε < quantumCapacity (phase p) / log 2 ∧ 1-ε < quantumCapacity (padded p) / log 2 ∧
      ∀ n : ℕ, (2*p)^n*(1/9^(n+1)/4) ≤ sInf (Phase.risks p (n+1)) ∧
        sInf (Phase.risks p (n+1)) ≤ (1/3)^(n+1)/2 := by
  obtain ⟨p,hp,h⟩ := Phase.almost_one he
  have a : p ∈ Ioo (0:ℝ) 1 := ⟨hp.1,by linarith [hp.2]⟩
  refine ⟨p,hp,phase_channel a,discard_channel.compose (phase_channel a),?_,?_,
    Phase.exponential ⟨hp.1.le,hp.2.le⟩⟩
  · rwa [phase_capacity a]
  · rwa [padded_capacity a]

end Quantum.Spin.Coding

end
