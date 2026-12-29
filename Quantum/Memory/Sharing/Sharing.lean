import Quantum.Foundations.Common

/-!
The finite-dimensional block estimate in Appendix C.2.
Use a different orthonormal basis on each side, diagonalizing its own effect.
The cross matrix `W` need not be diagonal. The coordinates of a joint vector
are arbitrary complex functions of the whole word of local indices.
-/

noncomputable section
open Finset Complex
open scoped BigOperators ComplexConjugate
namespace Quantum.Sharing

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

def energy (a : I → ℝ) (x : I → ℂ) := ∑ i, a i * ‖x i‖^2

def applyM (W : I → J → ℂ) (y : J → ℂ) (i : I) := ∑ j, W i j * y j

def cross (W : I → J → ℂ) (x : I → ℂ) (y : J → ℂ) :=
  ∑ i, (conj (x i) * applyM W y i).re

def Block (a : I → ℝ) (b : J → ℝ) (W : I → J → ℂ) :=
  ∀ x y, 2 * cross W x y ≤ energy a x + energy b y

def rev (W : I → J → ℂ) (j : J) (i : I) := conj (W i j)

theorem cross_rev (W : I → J → ℂ) (x : I → ℂ) (y : J → ℂ) :
    cross (rev W) y x = cross W x y := by
  unfold cross applyM rev
  simp only [Finset.mul_sum,Complex.re_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [← Complex.conj_re (conj (x i) * _), map_mul, map_mul, starRingEnd_self_apply]
  ring_nf

theorem Block.flip {a : I → ℝ} {b : J → ℝ} {W : I → J → ℂ} (h : Block a b W) :
    Block b a (rev W) := by
  intro y x
  rw [cross_rev,add_comm]
  exact h x y

theorem Block.weighted {a : I → ℝ} {b : J → ℝ} {W : I → J → ℂ}
    (h : Block a b W) (ha : ∀ i, 0 < a i) (y : J → ℂ) :
    ∑ i, ‖applyM W y i‖^2 / a i ≤ energy b y := by
  let x := fun i => (↑(a i) : ℂ)⁻¹ * applyM W y i
  have u : cross W x y = ∑ i, ‖applyM W y i‖^2 / a i := by
    apply sum_congr rfl
    intro i _
    dsimp [x]
    rw [map_mul,map_inv₀,Complex.conj_ofReal,mul_assoc,mul_comm (conj _),
      Complex.mul_conj,Complex.normSq_eq_norm_sq,← Complex.ofReal_inv,← Complex.ofReal_mul,
      Complex.ofReal_re,div_eq_inv_mul]
  have v : energy a x = ∑ i, ‖applyM W y i‖^2 / a i := by
    apply sum_congr rfl
    intro i _
    dsimp [x]
    rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (ha i)]
    have p := ha i
    field_simp
  have z := h x y
  rw [u,v] at z
  linarith

theorem Block.scale {a : I → ℝ} {b : J → ℝ} {W : I → J → ℂ}
    (h : Block a b W) {c : ℝ} (hc : 0 < c) :
    Block (fun i => c*a i) (fun j => b j/c) W := by
  intro x y
  have u := h (fun i => (c:ℂ)*x i) y
  have v : cross W (fun i => (c:ℂ)*x i) y = c*cross W x y := by
    simp only [cross,Finset.mul_sum,map_mul,Complex.conj_ofReal,mul_assoc,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rw [v] at u
  apply le_of_mul_le_mul_left _ hc
  have v₁ : c*energy (fun i => c*a i) x = energy a (fun i => (c:ℂ)*x i) := by
    simp only [energy,Finset.mul_sum,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc]
    apply sum_congr rfl
    intro i _
    ring
  have v₂ : c*energy (fun j => b j / c) y = energy b y := by
    simp only [energy,Finset.mul_sum]
    apply sum_congr rfl
    intro j _
    field_simp
  rw [mul_add,v₁,v₂]
  linarith

def kron (W : I → J → ℂ) (Z : K → L → ℂ) (i : I × K) (j : J × L) :=
  W i.1 j.1 * Z i.2 j.2

/-- The second block can depend on the left coordinate of the first block.
This permits the selection of the high spectral region at one receiver. -/
theorem Block.kron {a : I → ℝ} {b : J → ℝ} {c : I → K → ℝ} {d : L → ℝ}
    {W : I → J → ℂ} {Z : K → L → ℂ} (h : Block a b W) (ha : ∀ i, 0 < a i)
    (hd : ∀ l, 0 ≤ d l) (hc : ∀ i, Block (c i) d Z) :
    Block (fun i : I × K => a i.1 * c i.1 i.2) (fun j : J × L => b j.1 * d j.2)
      (Sharing.kron W Z) := by
  intro x y
  let u := fun i k => x (i,k)
  let v := fun i l => applyM W (fun j => y (j,l)) i
  have eq : cross (Sharing.kron W Z) x y = ∑ i, cross Z (u i) (v i) := by
    unfold cross
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro k _
    have e : applyM (Sharing.kron W Z) y (i,k) = applyM Z (v i) k := by
      unfold applyM
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp only [Sharing.kron,v,applyM,Finset.mul_sum,mul_assoc,mul_left_comm]
    rw [e]
  have w : ∑ i, energy (fun l => d l / a i) (v i) ≤ energy (fun j : J × L => b j.1*d j.2) y := by
    simp only [energy, Fintype.sum_prod_type]
    rw [Finset.sum_comm, Finset.sum_comm (s := (univ : Finset J))]
    apply sum_le_sum
    intro l _
    have e := mul_le_mul_of_nonneg_left (h.weighted ha (fun j => y (j,l))) (hd l)
    simp only [energy,Finset.mul_sum] at e
    convert e using 1
    · apply sum_congr rfl
      intro i _
      dsimp [v]
      ring
    · apply sum_congr rfl
      intro j _
      ring
  rw [eq,Finset.mul_sum]
  have l := sum_le_sum (s := univ) fun i _ => ((hc i).scale (ha i)) (u i) (v i)
  rw [sum_add_distrib] at l
  refine l.trans (add_le_add ?_ w)
  simp only [energy,Fintype.sum_prod_type,u,le_refl]

/-- Coordinate words for a tensor power, using a fixed association. -/
def Word (I : Type) : ℕ → Type
  | 0 => Unit
  | n+1 => I × Word I n

instance wordFinite (I : Type) [Fintype I] (n : ℕ) : Fintype (Word I n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ n ih => exact inferInstanceAs (Fintype (I × Word I n))

def power (a : I → ℝ) : (n : ℕ) → Word I n → ℝ
  | 0 => fun _ => 1
  | n+1 => fun (i : I × Word I n) => a i.1 * power a n i.2

def tensor (W : I → J → ℂ) : (n : ℕ) → Word I n → Word J n → ℂ
  | 0 => fun _ _ => 1
  | n+1 => kron W (tensor W n)

def total (a : I → ℝ) (t : ℝ) : (n : ℕ) → Word I n → ℝ
  | 0 => fun _ => 0
  | n+1 => fun (i : I × Word I n) => a i.1 - t + total a t n i.2

def UnitBlock (W : I → J → ℂ) := Block (fun _ => 1) (fun _ => 1) W

lemma trivial_block : Block (fun _ : Unit => 1) (fun _ : Unit => 1) (fun _ _ => 1) := by
  intro x y
  simp [cross,energy,applyM]
  have e := Complex.re_le_norm (conj (x ()) * y ())
  rw [norm_mul,Complex.norm_conj] at e
  simp at e
  nlinarith [sq_nonneg (‖x ()‖-‖y ()‖)]

omit [Fintype I] in
theorem power_lb {a : I → ℝ} {t : ℝ} (ht : 0 ≤ t) (ha : ∀ i, t ≤ a i)
    (n : ℕ) (i : Word I n) : t^n ≤ power a n i := by
  induction n with
  | zero => simp [power]
  | succ n ih =>
    change I × Word I n at i
    rw [power,pow_succ']
    exact mul_le_mul (ha _) (ih _) (pow_nonneg ht _) (ht.trans (ha _))

omit [Fintype I] in
theorem total_nn {a : I → ℝ} {t : ℝ} (ha : ∀ i, t ≤ a i)
    (n : ℕ) (i : Word I n) : 0 ≤ total a t n i := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    change I × Word I n at i
    exact add_nonneg (sub_nonneg.mpr (ha i.1)) (ih i.2)

theorem Block.tensor {a : I → ℝ} {b : J → ℝ} {W : I → J → ℂ}
    (h : Block a b W) (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (n : ℕ) :
    Block (power a n) (power b n) (Sharing.tensor W n) := by
  induction n with
  | zero => exact trivial_block
  | succ n ih =>
    exact h.kron ha (fun l => (pow_nonneg (show (0:ℝ) ≤ 0 from le_rfl) n).trans
      (power_lb le_rfl (fun j => (hb j).le) n l)) (fun _ => ih)

omit [Fintype I] in
lemma power_const (c : ℝ) (n : ℕ) : power (fun _ : I => c) n = fun _ => c^n := by
  induction n with
  | zero => simp [power]
  | succ n ih => rw [power,ih,pow_succ']; rfl

theorem UnitBlock.tensor {W : I → J → ℂ} (h : UnitBlock W) (n : ℕ) :
    UnitBlock (Sharing.tensor W n) := by
  have e := Block.tensor h (fun _ => by norm_num) (fun _ => by norm_num) n
  simpa [UnitBlock,power_const] using e

omit [Fintype I] [Fintype J] in
theorem tensor_rev (W : I → J → ℂ) (n : ℕ) :
    tensor (rev W) n = rev (tensor W n) := by
  induction n with
  | zero => funext i j; simp [rev,tensor]
  | succ n ih =>
    change kron (rev W) (tensor (rev W) n) = rev (kron W (tensor W n))
    rw [ih]
    funext j i
    simp [kron,rev]

theorem UnitBlock.bottom {b : J → ℝ} {W : I → J → ℂ} {t : ℝ}
    (h : UnitBlock W) (ht : 0 < t) (hb : ∀ j, t ≤ b j) :
    Block (fun _ => 1/t) b W := by
  have e := Block.scale h (show 0 < 1/t by positivity)
  simp only [mul_one,one_div,inv_inv] at e
  intro x y
  refine (e x y).trans (add_le_add ?_ ?_)
  · simp [one_div]
  · apply sum_le_sum
    intro j _
    exact mul_le_mul_of_nonneg_right (hb j) (sq_nonneg _)

theorem Block.mono {a a' : I → ℝ} {b b' : J → ℝ} {W : I → J → ℂ}
    (h : Block a b W) (ha : ∀ i, a i ≤ a' i) (hb : ∀ j, b j ≤ b' j) : Block a' b' W := by
  intro x y
  refine (h x y).trans (add_le_add ?_ ?_)
  · exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (ha i) (sq_nonneg _)
  · exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hb j) (sq_nonneg _)

/- Stop at the first running product exceeding two. On the rest of the
word, the opposite side is bounded below by t in each coordinate. -/
def stopped (a : I → ℝ) (t : ℝ) : (n : ℕ) → ℝ → Word I n → ℝ
  | 0 => fun _ _ => 1
  | n+1 => fun q (i : I × Word I n) =>
      if 2 < q then (1/t)^(n+1) else a i.1 * stopped a t n (q*a i.1) i.2

theorem block_stopped {a : I → ℝ} {b : J → ℝ} {W : I → J → ℂ} {t : ℝ}
    (h : Block a b W) (u : UnitBlock W) (ht : 0 < t)
    (ha : ∀ i, t ≤ a i) (hb : ∀ j, t ≤ b j) (n : ℕ) (q : ℝ) :
    Block (stopped a t n q) (power b n) (tensor W n) := by
  induction n generalizing q with
  | zero => exact trivial_block
  | succ n ih =>
    by_cases z : 2 < q
    · have e := Block.tensor (u.bottom ht hb) (fun _ => by positivity)
        (fun j => ht.trans_le (hb j)) (n+1)
      rw [power_const] at e
      exact e.mono (by intro i; simp [stopped,z]) (fun _ => le_rfl)
    · have e := h.kron (fun i => ht.trans_le (ha i)) (fun l => (pow_nonneg ht.le n).trans
        (power_lb ht.le hb n l)) (fun i => ih (q*a i))
      change Block _ (power b (n+1)) (tensor W (n+1)) at e
      exact e.mono (by intro i; simp [stopped,z]) (fun _ => le_rfl)

omit [Fintype I] in
lemma stopped_bounds {a : I → ℝ} {t : ℝ} (ht : 0 < t) (tu : t ≤ 1)
    (ha : ∀ i, t ≤ a i) (n : ℕ) (q : ℝ) (hq : 0 < q) (i : Word I n) :
    (q * stopped a t n q i = q * power a n i ∧
      q * stopped a t n q i ≤ q*t^n + 2*total a t n i) ∨
    (2 < q + 2*total a t n i ∧
      q * stopped a t n q i * t^n ≤ q + 2*total a t n i) := by
  induction n generalizing q with
  | zero => left; simp [stopped,power,total]
  | succ n ih =>
    change I × Word I n at i
    have h := total_nn ha (n+1) i
    by_cases z : 2 < q
    · right
      refine ⟨by linarith,?_⟩
      simp only [stopped,if_pos z,one_div,inv_pow,mul_assoc,inv_mul_cancel₀ (show t^(n+1) ≠ 0 by positivity),mul_one]
      linarith
    simp only [stopped,if_neg z,power,total,← mul_assoc q (a i.1),pow_succ']
    have l := mul_le_mul_of_nonneg_right (le_of_not_gt z) (sub_nonneg.mpr (ha i.1))
    rcases ih (q*a i.1) (mul_pos hq (ht.trans_le (ha i.1))) i.2 with u|v
    · left
      refine ⟨u.1,?_⟩
      have r := mul_le_of_le_one_right (mul_nonneg hq.le (sub_nonneg.mpr (ha i.1)))
        (pow_le_one₀ ht.le tu (n := n))
      linarith [u.2]
    · right
      have j := mul_le_of_le_one_right hq.le tu
      refine ⟨by linarith [v.1],?_⟩
      have r := mul_le_of_le_one_right (show 0 ≤ q * a i.1 + 2 * total a t n i.2 by linarith [v.1]) tu
      linarith [mul_le_mul_of_nonneg_right v.2 ht.le]

def charge (t : ℝ) (m : ℕ) : ℝ := 1 + 2^m + 4*m/t^(m-1)

lemma high_charge {t S X : ℝ} {n : ℕ} (ht : 0 < t) (hn : 1 ≤ n)
    (h : 2 < 1 + 2*S) (e : X*t^n ≤ 1+2*S) :
    2*X + 1 ≤ t^(n+1)+charge t (n+1)*S := by
  have a : 2 ≤ (2:ℝ)^(n+1) := by
    simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (show 1 ≤ n+1 by omega)
  have b : (2:ℝ) ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast (show 2 ≤ n+1 by omega)
  have u : 2*X ≤ 4*((n+1:ℕ):ℝ)/t^n * S := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right b (show 0 ≤ S by linarith)]
  unfold charge
  rw [Nat.add_sub_cancel]
  linarith [mul_le_mul_of_nonneg_right a (show 0 ≤ S by linarith),pow_nonneg ht.le (n+1)]

omit [Fintype I] in
theorem spectral_split {a : I → ℝ} {t : ℝ} (ht : 0 < t) (tu : t ≤ 1)
    (ha : ∀ i, t ≤ a i) {n : ℕ} (hn : 1 ≤ n) (i : Word I (n+1)) :
    let X := stopped a t (n+1) 1 i
    let Y := power a (n+1) i
    let D := t^(n+1) + charge t (n+1) * total a t (n+1) i
    (X = Y ∧ X ≤ D) ∨ 2*X+1 ≤ D := by
  change I × Word I n at i
  dsimp only
  simp only [stopped,if_neg (show ¬(2:ℝ) < 1 by norm_num),one_mul,power,total]
  have r := ha i.1
  have z : 0 ≤ total a t n i.2 := total_nn ha n i.2
  rcases stopped_bounds ht tu ha n (a i.1) (ht.trans_le r) i.2 with u|v
  · left
    refine ⟨u.1,?_⟩
    have b : 2 ≤ charge t (n+1) := by
      have l := one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n := n+1)
      unfold charge
      linarith [show 0 ≤ 4*((n+1:ℕ):ℝ)/t^(n+1-1) by positivity]
    have v := mul_le_of_le_one_right (sub_nonneg.mpr r) (pow_le_one₀ ht.le tu (n := n))
    rw [pow_succ']
    linarith [u.2,mul_le_mul_of_nonneg_right b (show 0 ≤ a i.1 - t + total a t n i.2 by linarith)]
  · right
    exact high_charge ht hn (by linarith [v.1]) (by linarith [v.2])

lemma cross_add (W : I → J → ℂ) (x x' : I → ℂ) (y : J → ℂ) :
    cross W (x+x') y = cross W x y + cross W x' y := by
  simp [cross,add_mul,sum_add_distrib]

lemma cross_add' (W : I → J → ℂ) (x : I → ℂ) (y y' : J → ℂ) :
    cross W x (y+y') = cross W x y + cross W x y' := by
  rw [← cross_rev,cross_add,cross_rev,cross_rev]

theorem split_energy {X Y D : I → ℝ}
    (h : ∀ i, (X i = Y i ∧ X i ≤ D i) ∨ 2*X i + 1 ≤ D i) (x : I → ℂ) :
    ∃ l r : I → ℂ, x = l+r ∧
    energy X (l+r+r) + energy Y l + 2*energy (fun _ => 1) r ≤ 2*energy D x := by
  classical
  let P := fun i => X i = Y i ∧ X i ≤ D i
  let l := fun i => if P i then x i else 0
  let r := fun i => if P i then 0 else x i
  refine ⟨l,r,?_,?_⟩
  · funext i
    by_cases j : P i <;> simp [l,r,j]
  simp only [energy,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases j : P i
  · simp only [Pi.add_apply,l,r,if_pos j,add_zero,norm_zero,ne_eq,OfNat.ofNat_ne_zero,
      not_false_eq_true,zero_pow,mul_zero]
    rw [← j.1]
    linarith [mul_le_mul_of_nonneg_right j.2 (sq_nonneg ‖x i‖)]
  · simp only [Pi.add_apply,l,r,if_neg j,zero_add,norm_zero,ne_eq,OfNat.ofNat_ne_zero,
      not_false_eq_true,zero_pow,mul_zero,add_zero,one_mul,← two_mul,norm_mul,Complex.norm_ofNat]
    linarith [mul_le_mul_of_nonneg_right ((h i).resolve_left j) (sq_nonneg ‖x i‖)]

theorem combine_blocks {X Y D : I → ℝ} {X' Y' D' : J → ℝ} {W : I → J → ℂ}
    (u : UnitBlock W) (a : Block X Y' W) (b : Block X' Y (rev W))
    (d : ∀ i, (X i = Y i ∧ X i ≤ D i) ∨ 2*X i + 1 ≤ D i)
    (d' : ∀ j, (X' j = Y' j ∧ X' j ≤ D' j) ∨ 2*X' j + 1 ≤ D' j) :
    Block D D' W := by
  intro x y
  obtain ⟨l,r,e,g⟩ := split_energy d x
  obtain ⟨l',r',e',g'⟩ := split_energy d' y
  have f := a (l+r+r) l'
  have f' := b (l'+r'+r') l
  rw [cross_rev] at f'
  rw [e,e',cross_add,cross_add',cross_add']
  rw [e] at g
  rw [e'] at g'
  rw [cross_add,cross_add] at f
  rw [cross_add',cross_add'] at f'
  linarith only [g,g',f,f',u r r']

def budget (a : I → ℝ) (t : ℝ) (m : ℕ) (i : Word I m) :=
  t^m + charge t m * total a t m i

/-- Equation (C10) in the two spectral bases. It suffices for W to
be contractive. This includes all changes between two orthonormal bases. -/
theorem tensor_bound {a : I → ℝ} {b : J → ℝ} {W : I → J → ℂ} {t : ℝ}
    (h : Block a b W) (u : UnitBlock W) (ht : 0 < t) (tu : t ≤ 1)
    (ha : ∀ i, t ≤ a i) (hb : ∀ j, t ≤ b j) (m : ℕ) :
    Block (budget a t m) (budget b t m) (tensor W m) := by
  cases m with
  | zero =>
    apply (u.tensor 0).mono <;> intro i <;> simp [budget,total]
  | succ n =>
    by_cases hn : n = 0
    · subst n
      apply (h.tensor (fun i => ht.trans_le (ha i)) (fun j => ht.trans_le (hb j)) 1).mono
      · intro i
        change I × Word I 0 at i
        norm_num [power,budget,total,charge]
        linarith [ha i.1]
      · intro j
        change J × Word J 0 at j
        norm_num [power,budget,total,charge]
        linarith [hb j.1]
    have p : 1 ≤ n := by omega
    have e := block_stopped h.flip (Block.flip u) ht hb ha (n+1) 1
    rw [tensor_rev] at e
    exact combine_blocks (u.tensor (n+1)) (block_stopped h u ht ha hb (n+1) 1) e
      (spectral_split ht tu ha p) (spectral_split ht tu hb p)

def flat (x : I → ℂ) := energy (fun _ => 1) x

lemma energy_affine (c d : ℝ) (a : I → ℝ) (x : I → ℂ) :
    energy (fun i => c + d * a i) x = c*flat x + d*energy a x := by
  simp only [energy,flat,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

lemma energy_const (c : ℝ) (x : I → ℂ) :
    energy (fun _ => c) x = c*flat x := by simp [flat,energy,mul_sum]

theorem power_angle {W : I → J → ℂ} {t : ℝ} (ht : 0 < t)
    (h : ∀ x y, 2*cross W x y ≤ t*(flat x + flat y)) (m : ℕ) (x : Word I m → ℂ)
    (y : Word J m → ℂ) : 2*cross (tensor W m) x y ≤ t^m*(flat x + flat y) := by
  have b : Block (fun _ => t) (fun _ => t) W := by
    intro x y
    rw [energy_const,energy_const,← mul_add]
    exact h x y
  have e := b.tensor (fun _ => ht) (fun _ => ht) m
  rw [power_const,power_const] at e
  rw [mul_add,← energy_const,← energy_const]
  exact e x y

omit [Fintype I] in
theorem total_scale (a : I → ℝ) (t C : ℝ) (m : ℕ) (i : Word I m) :
    total (fun j => t + C*a j) t m i = C*total a 0 m i := by
  induction m with
  | zero => simp [total]
  | succ m ih =>
    change I × Word I m at i
    simp only [total,ih]
    ring

theorem error_tensor {a : I → ℝ} {b : J → ℝ} {W : I → J → ℂ} {t C : ℝ}
    (u : UnitBlock W) (ht : 0 < t) (tu : t ≤ 1) (hc : 0 ≤ C)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (h : ∀ x y, 2*cross W x y ≤ t*(flat x + flat y) + C*(energy a x + energy b y))
    (m : ℕ) (x : Word I m → ℂ) (y : Word J m → ℂ) :
    2*cross (tensor W m) x y ≤ t^m*(flat x + flat y) +
      charge t m*C*(energy (total a 0 m) x + energy (total b 0 m) y) := by
  have e : Block (fun i => t + C*a i) (fun j => t + C*b j) W := by
    intro x y
    rw [energy_affine,energy_affine]
    linarith [h x y]
  have z := tensor_bound e u ht tu (fun i => le_add_of_nonneg_right (mul_nonneg hc (ha i)))
    (fun j => le_add_of_nonneg_right (mul_nonneg hc (hb j))) m x y
  unfold budget at z
  simp only [total_scale,← mul_assoc,energy_affine] at z
  linarith

end Quantum.Sharing
