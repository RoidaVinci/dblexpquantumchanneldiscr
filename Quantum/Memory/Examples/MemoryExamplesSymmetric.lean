import Quantum.Memory.Examples.MemoryExamplesDicke

noncomputable section
open Finset Quantum.Sharing Quantum.Capacity Set Real
open scoped InnerProductSpace ComplexConjugate
namespace Quantum.Individual.Examples

lemma product_dot {A : Type} [Fintype A] (x y : A → ℂ) (m : ℕ) :
    ∑ w, prodAmp x m w * conj (prodAmp y m w) = (∑ i, x i * conj (y i))^m := by
  induction m with
  | zero =>
    change (∑ _ : Unit, (1:ℂ)*conj 1) = _
    simp
  | succ m ih =>
    change (∑ w : A × Word A m, (x w.1 * prodAmp x m w.2) * conj (y w.1 * prodAmp y m w.2)) = _
    rw [Fintype.sum_prod_type,pow_succ',← ih,Capacity.expand]
    refine sum_congr rfl fun i _ => sum_congr rfl fun w _ => ?_
    rw [map_mul]; ring

def packetInput (m : ℕ) (x : V Bool) : V (Fin (m+1)) :=
  WithLp.toLp 2 (coordinates (prodAmp x.ofLp m))

lemma embed_packet (m : ℕ) (x : V Bool) (w : Word Bool m) :
    (embed m (packetInput m x)).ofLp w = prodAmp x.ofLp m w :=
  dicke_expand (product_symmetric _ _) w

lemma packet_gram (m : ℕ) (x y : V Bool) :
    ⟪packetInput m x,packetInput m y⟫_ℂ = ⟪x,y⟫_ℂ^m := by
  rw [← embed_inner]
  simp only [PiLp.inner_apply,RCLike.inner_apply,embed_packet,product_dot]

lemma packet_unit (m : ℕ) {x : V Bool} (hx : ‖x‖ = 1) : ‖packetInput m x‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [norm_sq_eq_re_inner (𝕜:=ℂ),packet_gram,inner_self_eq_norm_sq_to_K,hx]
  simp

def ray (v : ℝ) : V Bool := WithLp.toLp 2 (fun i => if i then (↑(√(1-v^2)) : ℂ) else v)

lemma ray_unit {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) : ‖ray v‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  have e : 0 ≤ 1-v^2 := by nlinarith [hv.1,hv.2]
  rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_bool]
  simp [ray,sq_abs,Real.sq_sqrt e]

lemma ray_cross (v : ℝ) : ⟪ray 1,ray v⟫_ℂ = v := by
  rw [PiLp.inner_apply,Fintype.sum_bool]
  simp [ray,RCLike.inner_apply]

end Quantum.Individual.Examples
