import Quantum.Spin.Capacity.Converse

/-! # Phase patterns and concentration of their probabilities -/

/-! ## Coding Words -/

noncomputable section
open Quantum.Sharing Quantum.Capacity Finset Real
namespace Quantum.Spin.Coding

abbrev W := Word Bool
def shift : (n : ℕ) → W n → W n → W n
  | 0 => fun _ x => x
  | n+1 => fun (e x : Bool × W n) => (move e.1 x.1,shift n e.2 x.2)

lemma undo (n : ℕ) (e x : W n) : shift n e (shift n e x) = x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Bool × W n at e x
    simp only [shift,ih];cases e.1 <;> simp [move] <;> rfl

lemma swap (n : ℕ) (e x : W n) : shift n e x = shift n x e := by
  induction n with
  | zero => exact @Subsingleton.elim Unit _ x e
  | succ n ih =>
    change Bool × W n at e x
    change (move e.1 x.1,shift n e.2 x.2) = (move x.1 e.1,shift n x.2 e.2)
    rw [ih];cases e.1 <;> cases x.1 <;> rfl

def trans (n : ℕ) (e : W n) : W n ≃ W n := ⟨shift n e,shift n e,undo n e,undo n e⟩

def branch (n : ℕ) (e : W n) := perm (shift n e)
lemma validBranch (n : ℕ) (e : W n) : channel (branch n e) := perm_channel _ (trans n e).injective

lemma size (n : ℕ) : Fintype.card (W n) = 2^n := by
  induction n with
  | zero => exact Fintype.card_unit
  | succ n ih =>
    change Fintype.card (Bool × W n) = _
    rw [Fintype.card_prod,Fintype.card_bool,ih,pow_succ']

lemma tensorPerm {A B : Type} (f : A → A) (g : B → B) :
    parallel (perm f) (perm g) = perm (fun x : A × B => (f x.1,g x.2)) := by
  classical
  funext i j x y
  simp only [parallel,perm,route,Prod.ext_iff]
  split_ifs <;> norm_num <;> tauto

lemma words (p : ℝ) (n : ℕ) : uses (shifted p) n = mix (power (prob p) n) (branch n) := by
  induction n with
  | zero =>
    funext i j x y
    change Unit at i j x y
    cases i; cases j; cases x; cases y
    change (1:ℂ) = ∑ _ : Unit, ((1:ℝ):ℂ) * perm (id : Unit → Unit) () () () ()
    simp [perm,route]
  | succ n ih =>
    rw [uses,ih]
    funext i j x y
    have h (b : Bool) (e : W n) : branch (n+1) (b,e) = parallel (perm (move b)) (branch n e) := by
      unfold branch;rw [tensorPerm];rfl
    change (Bool × W n) at i j x y
    change _ = ∑ e : Bool × W n, (↑(prob p e.1 * power (prob p) n e.2):ℂ) *
      branch (n+1) (e.1,e.2) i j x y
    simp only [shifted,parallel,mix,Fintype.sum_prod_type,Capacity.expand,h,Complex.ofReal_mul]
    apply sum_congr rfl;intro b _;apply sum_congr rfl;intro e _;ring

lemma fair : phase (1/2) = erase Bool := by
  funext i j x y
  cases i <;> cases j <;> cases x <;> cases y <;>
    norm_num [phase,mix,prob,atom,kraus,Phase.coeff,Phase.ket,Phase.flip,both,Fintype.sum_bool,erase,route]

lemma weights (p : ℝ) (n : ℕ) : ∑ e, power (prob p) n e = 1 := by
  induction n with
  | zero => change (∑ _ : Unit, (1:ℝ)) = 1;simp
  | succ n ih =>
    change (∑ e : Bool × W n, prob p e.1 * power (prob p) n e.2) = 1
    rw [Fintype.sum_prod_type,Fintype.sum_bool];dsimp only
    rw [← mul_sum,← mul_sum,ih];norm_num [prob]

def score {n d : ℕ} (P : Kernel (Fin d) (W n)) (Q : Kernel (W n) (Fin d)) (e : W n) :=
  fidelity (compose (compose P (branch n e)) Q)

theorem total_score {n d : ℕ} {P : Kernel (Fin d) (W n)} {Q : Kernel (W n) (Fin d)}
    (a : channel P) (b : channel Q) (hd : 1 ≤ d) : ∑ e, score P Q e ≤ (2:ℝ)^n/d := by
  have h := classical_bound (a.compose (copies had_channel n)) ((copies had_channel n).compose b)
    (by rw [Fintype.card_fin];omega)
  have x : compose (compose P (uses (shifted (1/2)) n)) Q = compose (compose
      (compose P (uses H n)) (erase (W n))) (compose (uses H n) Q) := by
    rw [← rotate,fair,distribute,distribute,erase_uses];simp only [compose_assoc]
  have t : prob (1/2) = fun _ => (1:ℝ)/2 := by funext i;cases i <;> norm_num [prob]
  rw [← x,words,coded_mix,t,power_const,Fintype.card_fin,← mul_sum,one_div,inv_pow,
    inv_mul_le_iff₀ (by positivity)] at h
  simpa only [score,← mul_div_assoc,mul_one] using h

end Quantum.Spin.Coding

end

/-! ## Coding Typical -/

noncomputable section
open Quantum.Sharing Quantum.Capacity Finset Real Filter Set
open scoped Topology
namespace Quantum.Spin.Coding
variable {p δ : ℝ}

def mass (p : ℝ) := power (prob p)
def entropy (p : ℝ) := -(p*log p + (1-p)*log (1-p))
def centered (p : ℝ) (n : ℕ) (e : W n) := log (mass p n e) + n*entropy p
def var (p : ℝ) := p*(log p + entropy p)^2 + (1-p)*(log (1-p)+entropy p)^2

lemma weightpos (hp : p ∈ Ioo (0:ℝ) 1) (i : Bool) : 0 < prob p i := by
  cases i;exact sub_pos.mpr hp.2;exact hp.1

lemma masspos (hp : p ∈ Ioo (0:ℝ) 1) (n : ℕ) (e : W n) : 0 < mass p n e := by
  induction n with
  | zero => exact zero_lt_one
  | succ n ih => change Bool × W n at e;exact mul_pos (weightpos hp e.1) (ih e.2)

lemma total_mass (p : ℝ) (n : ℕ) : ∑ e, mass p n e = 1 := weights p n

lemma mean_var (hp : p ∈ Ioo (0:ℝ) 1) (n : ℕ) :
    (∑ e, mass p n e * centered p n e) = 0 ∧
    (∑ e, mass p n e * (centered p n e)^2) = n*var p := by
  induction n with
  | zero =>
    change (∑ _ : Unit, (1:ℝ)*(log 1+(↑(0:ℕ):ℝ)*entropy p)) = 0 ∧
      (∑ _ : Unit, (1:ℝ)*(log 1+(↑(0:ℕ):ℝ)*entropy p)^2) = _
    simp
  | succ n ih =>
    have v (i : Bool) (e : W n) : centered p (n+1) (i,e) = log (prob p i)+entropy p+centered p n e := by
      change log (prob p i * mass p n e) + (↑(n+1:ℕ):ℝ)*entropy p = _
      rw [Real.log_mul (weightpos hp i).ne' (masspos hp n e).ne',centered];push_cast;ring
    have a (i : Bool) : (∑ e : W n, mass p (n+1) (i,e) * centered p (n+1) (i,e)) =
        prob p i * (log (prob p i)+entropy p) := by
      simp only [v,show ∀ e : W n, mass p (n+1) (i,e) = prob p i * mass p n e from fun _ => rfl,
        mul_assoc,mul_add,sum_add_distrib,← mul_sum,← sum_mul,ih.1,total_mass,mul_zero,add_zero,one_mul]
    have b (i : Bool) : (∑ e : W n, mass p (n+1) (i,e) * (centered p (n+1) (i,e))^2) =
        prob p i * ((log (prob p i)+entropy p)^2+n*var p) := by
      let c := log (prob p i)+entropy p
      have k (e : W n) : mass p (n+1) (i,e)*(centered p (n+1) (i,e))^2 =
          prob p i * (mass p n e*c^2+2*c*(mass p n e*centered p n e)+mass p n e*(centered p n e)^2) := by
        rw [v];change prob p i * mass p n e * (c+centered p n e)^2 = _;ring
      simp only [k,← mul_sum,sum_add_distrib,← sum_mul,total_mass,ih.1,ih.2,mul_zero,add_zero,one_mul,c]
    change (∑ e : Bool × W n, mass p (n+1) e*centered p (n+1) e) = 0 ∧
      (∑ e : Bool × W n, mass p (n+1) e*(centered p (n+1) e)^2) = _
    simp only [Fintype.sum_prod_type,Fintype.sum_bool,a,b,prob,if_true,Bool.false_eq_true,if_false,
      Nat.cast_add,Nat.cast_one]
    constructor
    · unfold entropy;ring
    · unfold var;ring

def typical (p δ : ℝ) (n : ℕ) : Finset (W n) :=
  univ.filter fun e => |centered p n e| ≤ n*δ

def tail (p δ : ℝ) (n : ℕ) : ℝ := var p / (δ^2 * n)

theorem concentration (hp : p ∈ Ioo (0:ℝ) 1) (hd : 0 < δ) {n : ℕ} (hn : 0 < n) :
    1-tail p δ n ≤ ∑ e ∈ typical p δ n, mass p n e := by
  have q (e : W n) : mass p n e * ((n:ℝ)*δ)^2 ≤
      mass p n e * (centered p n e)^2 +
      (if |centered p n e| ≤ n*δ then mass p n e else 0) * ((n:ℝ)*δ)^2 := by
    have pos := masspos hp n e
    split
    · exact le_add_of_nonneg_left (by positivity)
    · rename_i h
      rw [zero_mul,add_zero]
      exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by positivity) (le_of_not_ge h) 2).trans_eq
        (sq_abs _)) pos.le
  have a := sum_le_sum (s:=univ) fun e _ => q e
  rw [← sum_mul,total_mass,one_mul,sum_add_distrib,(mean_var hp n).2,← sum_mul,← sum_filter] at a
  unfold tail typical
  rw [sub_le_comm,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<n by positivity)
  linarith only [a]

lemma typical_size (hp : p ∈ Ioo (0:ℝ) 1) (δ : ℝ) (n : ℕ) :
    ((typical p δ n).card:ℝ) ≤ exp (n*(entropy p+δ)) := by
  have b (e : W n) (h : e ∈ typical p δ n) : 1 ≤ mass p n e * exp (n*(entropy p+δ)) := by
    have l := (abs_le.mp (mem_filter.mp h).2).1
    unfold centered at l
    rw [← Real.exp_log (masspos hp n e),← Real.exp_add,Real.one_le_exp_iff];linarith
  have a := sum_le_sum b
  rw [sum_const,nsmul_eq_mul,mul_one,← sum_mul] at a
  have s : ∑ e ∈ typical p δ n, mass p n e ≤ 1 := by
    rw [← total_mass p n]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => (masspos hp n i).le)
  exact a.trans (mul_le_of_le_one_left (Real.exp_pos _).le s)

lemma typical_max (hp : p ∈ Ioo (0:ℝ) 1) {n : ℕ} {e : W n} (h : e ∈ typical p δ n) :
    mass p n e ≤ exp (n*(δ-entropy p)) := by
  have g := (abs_le.mp (mem_filter.mp h).2).2
  rw [← Real.log_le_iff_le_exp (masspos hp n e)];unfold centered at g;linarith

theorem tail_vanish (p δ : ℝ) : Tendsto (tail p δ) atTop (𝓝 0) := by
  unfold tail
  simp_rw [← div_div]
  exact tendsto_const_div_atTop_nhds_zero_nat _

def limit (p : ℝ) := log 2 - entropy p

lemma nonnegative (hp : p ∈ Ioo (0:ℝ) 1) : 0 ≤ limit p := by
  have a : 0 < 1-p := sub_pos.mpr hp.2
  have b := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (show 0 < (1:ℝ)/2/p by have := hp.1;positivity)) hp.1.le
  have c := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (show 0 < (1:ℝ)/2/(1-p) by positivity)) a.le
  rw [Real.log_div (by norm_num) hp.1.ne',Real.log_div one_ne_zero (by norm_num),Real.log_one,
    mul_sub _ _ 1,mul_div_cancel₀ _ hp.1.ne'] at b
  rw [Real.log_div (by norm_num) a.ne',Real.log_div one_ne_zero (by norm_num),Real.log_one,
    mul_sub _ _ 1,mul_div_cancel₀ _ a.ne'] at c
  unfold limit entropy;linarith only [b,c]

lemma small (hd : 0 < δ) : Tendsto (fun n : ℕ => exp (-(n:ℝ)*δ)) atTop (𝓝 0) := by
  have e (n : ℕ) : exp (-(n:ℝ)*δ) = exp (-δ)^n := by rw [← Real.exp_nat_mul];ring_nf
  simp_rw [e]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))

theorem code_upper (hp : p ∈ Ioo (0:ℝ) 1) (hd : 0 < δ) {n d : ℕ} (hn : 0 < n) {f : ℝ}
    (c : Code (shifted p) n d f) (r : (limit p+2*δ)*n ≤ log d) :
    f ≤ tail p δ n + exp (-(n:ℝ)*δ) := by
  obtain ⟨h,P,Q,a,b,rfl⟩ := c
  rw [words,coded_mix]
  let B := exp (n*(δ-entropy p))
  have g (e : W n) : mass p n e * score P Q e ≤ mass p n e -
      (if |centered p n e| ≤ n*δ then mass p n e else 0) + B*score P Q e := by
    have z := fidelity_bounds ((a.compose (validBranch n e)).compose b)
    have s : score P Q e ∈ Icc (0:ℝ) 1 := z
    split
    · rename_i he;rw [sub_self,zero_add]
      exact mul_le_mul_of_nonneg_right (typical_max hp (mem_filter.mpr ⟨mem_univ e,he⟩)) s.1
    · rw [sub_zero]
      exact (mul_le_of_le_one_right (masspos hp n e).le s.2).trans
        (le_add_of_nonneg_right (mul_nonneg (exp_pos _).le s.1))
  have y := sum_le_sum (s:=univ) fun e _ => g e
  rw [sum_add_distrib,sum_sub_distrib,total_mass,← sum_filter,← mul_sum] at y
  refine y.trans (add_le_add (sub_le_comm.mp (concentration hp hd hn)) ?_)
  refine (mul_le_mul_of_nonneg_left (total_score a b h) (exp_pos _).le).trans ?_
  have hD : (0:ℝ)<d := by exact_mod_cast (show 0<d by omega)
  rw [← mul_div_assoc,div_le_iff₀ hD,← Real.log_le_log_iff (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_exp,log_pow,log_mul (by positivity) hD.ne',log_exp]
  unfold limit at r;linarith only [r]

theorem upper (hp : p ∈ Ioo (0:ℝ) 1) {r : ℝ} (h : Achievable (shifted p) r) : r ≤ limit p := by
  by_contra! hr
  let δ := (r-limit p)/3
  have hd : 0 < δ := by unfold δ;linarith
  obtain ⟨n,d,f,c,hn,hf,a⟩ := h
  have s := ((tail_vanish p δ).add (small hd)).comp hn
  rw [zero_add] at s
  obtain ⟨i,⟨i1,i2⟩,i3,i4⟩ := (((hn.eventually (eventually_gt_atTop 0)).and
    (a (limit p+2*δ) (by unfold δ;linarith))).and ((s.eventually (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num))).and
    (hf.eventually (lt_mem_nhds (show (1:ℝ)/2<1 by norm_num))))).exists
  exact not_lt.mpr (code_upper hp hd i1 (c i) i2) (lt_trans i3 i4)

end Quantum.Spin.Coding

end
