import Quantum.Memory.Sharing.SharingProtocol
import Quantum.Foundations.Conversion
import Quantum.Examples.FlagDetector.Protocol
import Mathlib.Analysis.InnerProductSpace.Spectrum

noncomputable section
open Finset Real Set Quantum.Qubit
open scoped InnerProductSpace ComplexConjugate
namespace Quantum.Sharing

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

def prodAmp (x : I → ℂ) : (m : ℕ) → Word I m → ℂ
  | 0 => fun _ => 1
  | n+1 => fun i : I × Word I n => x i.1 * prodAmp x n i.2

lemma prod_flat (x : I → ℂ) (m : ℕ) : flat (prodAmp x m) = flat x ^ m := by
  induction m with
  | zero =>
    change flat (fun _ : Unit => (1:ℂ)) = _
    simp [flat,energy]
  | succ n ih =>
    change flat (fun i : I × Word I n => x i.1 * prodAmp x n i.2) = _
    rw [pow_succ',← ih]
    simp only [flat,energy,Fintype.sum_prod_type,one_mul,sum_mul,mul_sum,norm_mul,mul_pow]
    rw [sum_comm]

lemma prod_cost (a : I → ℝ) (x : I → ℂ) (h : flat x = 1) (m : ℕ) :
    energy (total a 0 m) (prodAmp x m) = (m:ℝ)*energy a x := by
  induction m with
  | zero => simp [energy,total]
  | succ n ih =>
    change energy (fun i : I × Word I n => a i.1 - 0 + total a 0 n i.2)
      (fun i => x i.1 * prodAmp x n i.2) = _
    have e : energy (fun i : I × Word I n => a i.1 - 0 + total a 0 n i.2)
        (fun i => x i.1 * prodAmp x n i.2) =
        energy a x * flat (prodAmp x n) + flat x * energy (total a 0 n) (prodAmp x n) := by
      simp only [flat,energy,Fintype.sum_prod_type,one_mul,sum_mul,mul_sum,norm_mul,mul_pow,
        sub_zero,← sum_add_distrib]
      rw [sum_comm (s := (univ : Finset (Word I n)))]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      ring
    rw [e,prod_flat,h,one_pow,ih]
    push_cast
    ring

lemma prod_dot (W : I → J → ℂ) (x : I → ℂ) (y : J → ℂ) (m : ℕ) :
    dot (tensor W m) (prodAmp x m) (prodAmp y m) = dot W x y ^ m := by
  induction m with
  | zero =>
    change dot (fun _ _ : Unit => (1:ℂ)) (fun _ => 1) (fun _ => 1) = _
    simp [dot,applyM]
  | succ n ih =>
    change dot (kron W (tensor W n)) (fun i : I × Word I n => x i.1 * prodAmp x n i.2)
      (fun j : J × Word J n => y j.1 * prodAmp y n j.2) = _
    rw [pow_succ',← ih]
    simp only [dot,applyM,kron,map_mul,Fintype.sum_prod_type]
    rw [sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro k _
    simp only [mul_sum,sum_mul]
    rw [sum_comm (s := (univ : Finset (Word J n)))]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro l _
    ring

def coords (A : OrthonormalBasis I ℂ E) (x : E) := fun i => A.repr x i

@[simp] lemma coords_flat (A : OrthonormalBasis I ℂ E) (x : E) :
    flat (coords A x) = ‖x‖^2 := by
  simp [coords,flat,energy,OrthonormalBasis.repr_apply_apply,A.sum_sq_norm_inner_right]

lemma coords_dot (A : OrthonormalBasis I ℂ E) (B : OrthonormalBasis J ℂ E) (x y : E) :
    dot (overlap A B) (coords A x) (coords B y) = ⟪x,y⟫_ℂ := by
  unfold dot applyM coords overlap
  simp only [OrthonormalBasis.repr_apply_apply,inner_conj_symm,
    B.sum_inner_mul_inner,A.sum_inner_mul_inner]

lemma Diagonal.coords_cost {p : E → ℝ} (A : Diagonal I p) (x : E) :
    energy A.cost (coords A.basis x) = p x := by
  rw [← A.spec,synth]
  change p (A.basis.repr.symm (A.basis.repr x)) = p x
  simp

lemma zero_add_energy {a : I → ℝ} {x : I → ℂ} (ha : ∀ i, 0 ≤ a i)
    (hx : energy a x = 0) (y : I → ℂ) : energy a (x+y) = energy a y := by
  have h := (sum_eq_zero_iff_of_nonneg (s := univ)
    (fun i _ => mul_nonneg (ha i) (sq_nonneg ‖x i‖))).mp hx
  apply sum_congr rfl
  intro i hi
  have u := h i hi
  simp at u
  rcases u with z|z <;> simp [z]

lemma energy_scale (a : I → ℝ) (x : I → ℂ) (c : ℂ) :
    energy a (c • x) = ‖c‖^2 * energy a x := by
  simp only [energy,Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow,mul_sum]
  apply sum_congr rfl
  intro i _
  ring

def amplitude (A : OrthonormalBasis I ℂ E) (x : E) (m : ℕ) := prodAmp (coords A x) m

lemma Diagonal.prod_energy {p : E → ℝ} (A : Diagonal I p) {x : E} (hx : ‖x‖ = 1) (m : ℕ) :
    energy (total A.cost 0 m) (amplitude A.basis x m) = (m:ℝ)*p x := by
  rw [amplitude,prod_cost _ _ (by simp [hx]),A.coords_cost]

lemma Diagonal.cancel {p : E → ℝ} (A : Diagonal I p) {x y : E}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (z : p x = 0) (m : ℕ) (c d : ℂ) :
    energy (total A.cost 0 m) (c • amplitude A.basis x m + d • amplitude A.basis y m) =
      ‖d‖^2 * ((m:ℝ)*p y) := by
  rw [zero_add_energy (total_nn A.nn m) (by rw [energy_scale,A.prod_energy hx,z];ring),
    energy_scale,A.prod_energy hy]

lemma dot_add (W : I → J → ℂ) (x y : I → ℂ) (z : J → ℂ) :
    dot W (x+y) z = dot W x z + dot W y z := by simp [dot,add_mul,sum_add_distrib]

lemma dot_add' (W : I → J → ℂ) (x : I → ℂ) (y z : J → ℂ) :
    dot W x (y+z) = dot W x y + dot W x z := by simp [dot,applyM,mul_add,sum_add_distrib]

lemma dot_scale (W : I → J → ℂ) (x : I → ℂ) (y : J → ℂ) (c d : ℂ) :
    dot W (c • x) (d • y) = conj c * d * dot W x y := by
  simp only [dot,applyM,Pi.smul_apply,smul_eq_mul,map_mul,mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

def packet (A : OrthonormalBasis I ℂ E) (x y : E) (m : ℕ) (c d : ℂ) :=
  c • amplitude A x m + d • amplitude A y m

lemma packet_dot (A : OrthonormalBasis I ℂ E) (B : OrthonormalBasis J ℂ E)
    {x y : E} {t : ℝ} (xy : Pair t x y) (m : ℕ) (c d u v : ℂ) :
    dot (tensor (overlap A B) m) (packet A x y m c d) (packet B x y m u v) =
      conj c * u + conj c * v * (t:ℂ)^m + (conj d * u * (t:ℂ)^m + conj d * v) := by
  simp only [packet,dot_add,dot_add',dot_scale,amplitude,prod_dot,coords_dot,
    inner_self_eq_norm_sq_to_K,xy.left,xy.right,xy.cross,xy.flip.cross]
  simp
  ring

lemma packet_flat (A : OrthonormalBasis I ℂ E)
    {x y : E} {t : ℝ} (xy : Pair t x y) (m : ℕ) (c d : ℂ) :
    flat (packet A x y m c d) =
      (conj c * c + conj c * d * (t:ℂ)^m + (conj d * c * (t:ℂ)^m + conj d * d)).re := by
  rw [← packet_dot A A xy]
  have eq : ∀ (n : ℕ) (u : Word I n → ℂ) (i : Word I n),
      applyM (tensor (overlap A A) n) u i = u i := by
    classical
    intro n
    induction n with
    | zero =>
      change ∀ (u : Unit → ℂ) (i : Unit), applyM (fun _ _ : Unit => 1) u i = u i
      simp [applyM]
    | succ n ih =>
      change ∀ (u : I × Word I n → ℂ) (i : I × Word I n),
        applyM (kron (overlap A A) (tensor (overlap A A) n)) u i = u i
      intro u i
      simp only [applyM,Fintype.sum_prod_type,kron,overlap,
        orthonormal_iff_ite.mp A.orthonormal,ite_mul,zero_mul,one_mul]
      rw [sum_eq_single i.1]
      · simpa [applyM,overlap] using (ih (fun j => u (i.1,j)) i.2)
      · intro b _ h; simp [Ne.symm h]
      · simp
  simp only [flat,energy,dot,eq,Complex.re_sum,Complex.conj_mul',one_mul,
    ← Complex.ofReal_pow,Complex.ofReal_re]

end Quantum.Sharing
