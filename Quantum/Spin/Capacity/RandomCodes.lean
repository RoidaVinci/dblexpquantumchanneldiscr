import Quantum.Spin.Capacity.TypicalWords

/-! # Packing phase patterns and averaging over codes -/

/-! ## Coding Pack -/

noncomputable section
open Quantum.Sharing Quantum.Capacity Finset Real
namespace Quantum.Spin.Coding
open Classical
variable {n d : ℕ}

abbrev Book (n d : ℕ) := Fin d → W n

def isolated (C : Book n d) (i : Fin d) := ∀ j, C j = C i → j = i
def tag (C : Book n d) (i : Fin d) : Option (Fin d) := if isolated C i then none else some i
def enc (C : Book n d) := route C (tag C)

theorem enc_channel (C : Book n d) : channel (enc C) := by
  apply route_channel
  intro i j h e
  by_cases a : isolated C i
  · exact (a j h.symm).symm
  by_cases b : isolated C j
  · exact b i h
  simpa [tag,a,b] using e

def unique (C : Book n d) (S : Finset (W n)) (i : Fin d) (e : W n) :=
  ∀ j, j ≠ i → ∀ z ∈ S, shift n z (C j) ≠ shift n e (C i)

def decIndex (hd : 0 < d) (C : Book n d) (S : Finset (W n)) (x : W n) : Fin d :=
  if h : ∃ i, ∃ z ∈ S, shift n z (C i) = x then h.choose else ⟨0,hd⟩

lemma identifies (hd : 0 < d) (C : Book n d) (S : Finset (W n)) {i : Fin d} {e : W n}
    (he : e ∈ S) (h : unique C S i e) :
    isolated C i ∧ decIndex hd C S (shift n e (C i)) = i := by
  have a : ∃ j, ∃ z ∈ S, shift n z (C j) = shift n e (C i) := ⟨i,e,he,rfl⟩
  refine ⟨fun j u => by_contra fun ne => h j ne e he (congrArg _ u),?_⟩
  rw [decIndex,dif_pos a]
  obtain ⟨z,hz,k⟩ := a.choose_spec
  exact by_contra fun ne => h a.choose ne z hz k

def dec (hd : 0 < d) (C : Book n d) (S : Finset (W n)) :=
  route (decIndex hd C S) (fun x => shift n (C (decIndex hd C S x)) x)

theorem dec_channel (hd : 0 < d) (C : Book n d) (S : Finset (W n)) : channel (dec hd C S) := by
  apply route_channel
  intro i j h e
  rw [h] at e
  exact (trans n _).injective e

lemma after_route {A B X E : Type} [Fintype B] (f : A → B) (u : A → E) (Q : Kernel B X)
    (i j : A) (x y : X) : compose (route f u) Q i j x y =
      if u i = u j then Q (f i) (f j) x y else 0 := by
  by_cases h : u i = u j <;> simp [compose,route,h,ite_and,ite_mul]

def collision (S : Finset (W n)) (C : Book n d) (i : Fin d) (e : W n) : ℝ :=
  ∑ j, ∑ z ∈ S, if j ≠ i ∧ shift n z (C j) = shift n e (C i) then (1:ℝ) else 0

lemma collision_nn (S : Finset (W n)) (C : Book n d) (i : Fin d) (e : W n) :
    0 ≤ collision S C i e := by unfold collision;positivity

lemma collision_one {S : Finset (W n)} {C : Book n d} {i : Fin d} {e : W n}
    (a : ¬unique C S i e) : 1 ≤ collision S C i e := by
  unfold unique at a;push Not at a
  obtain ⟨j,hj,z,hz,v⟩ := a
  unfold collision
  refine le_trans ?_ (single_le_sum (fun k _ => by positivity) (mem_univ j))
  refine le_trans ?_ (single_le_sum (fun k _ => by positivity) hz)
  simp [v,hj]

def response (hd : 0 < d) (C : Book n d) (S : Finset (W n)) (e : W n) :=
  compose (compose (enc C) (branch n e)) (dec hd C S)

lemma entry (hd : 0 < d) (C : Book n d) (S : Finset (W n)) {e : W n} (he : e ∈ S) (i j : Fin d) :
    1 - collision S C i e - collision S C j e ≤ (response hd C S e i j i j).re := by
  have a := collision_nn S C i e
  have b := collision_nn S C j e
  rw [response,compose_assoc,enc,after_route]
  have u : 0 ≤ (compose (branch n e) (dec hd C S) (C i) (C j) i j).re := by
    unfold branch perm dec
    rw [after_route];simp only [if_true,route];split <;> simp
  by_cases hi : unique C S i e
  · by_cases hj : unique C S j e
    · obtain ⟨ai,bi⟩ := identifies hd C S he hi
      obtain ⟨aj,bj⟩ := identifies hd C S he hj
      have g (x : W n) : shift n x (shift n e x) = e := by rw [swap n e x,undo]
      unfold branch perm dec
      rw [if_pos (show tag C i = tag C j by simp [tag,ai,aj]),after_route]
      simp only [if_true,route,bi,bj,g,and_self,Complex.one_re];linarith
    · have h := collision_one hj;split <;> (try simp only [Complex.zero_re]) <;> linarith
  · have h := collision_one hi;split <;> (try simp only [Complex.zero_re]) <;> linarith

def loss (S : Finset (W n)) (C : Book n d) (e : W n) := (∑ i, collision S C i e)/d

theorem performance (hd : 0 < d) (C : Book n d) (S : Finset (W n)) {e : W n} (he : e ∈ S) :
    1 - 2*loss S C e ≤ score (enc C) (dec hd C S) e := by
  have a := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ => entry hd C S he i j
  simp only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
    ← mul_sum,← Complex.re_sum] at a
  change _ ≤ fidelity (response hd C S e)
  unfold fidelity loss
  rw [Fintype.card_fin,le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) a
  field_simp;ring

end Quantum.Spin.Coding

end

/-! ## Coding Average -/

noncomputable section
open Quantum.Sharing Quantum.Capacity Finset Real
namespace Quantum.Spin.Coding
open Classical
variable {n d : ℕ} {p δ : ℝ}

-- Moving a single codeword permutes the ensemble of all codebooks.
def twist (j : Fin d) (b : W n) : Book n d ≃ Book n d where
  toFun C k := if k = j then shift n b (C k) else C k
  invFun C k := if k = j then shift n b (C k) else C k
  left_inv C := by funext k;by_cases h : k = j <;> simp [h,undo]
  right_inv C := by funext k;by_cases h : k = j <;> simp [h,undo]

lemma pair_count {i j : Fin d} (h : j ≠ i) (z e : W n) :
    (∑ C : Book n d, if shift n z (C j) = shift n e (C i) then (1:ℝ) else 0) =
      (Fintype.card (Book n d):ℝ)/2^n := by
  let g (C : Book n d) := if shift n z (C j) = shift n e (C i) then (1:ℝ) else 0
  have fixed (C : Book n d) : ∑ b, g (twist j b C) = 1 := by
    let U := (trans n (C j)).trans (trans n z)
    have E (b : W n) : g (twist j b C) = if U b = shift n e (C i) then (1:ℝ) else 0 := by
      simp [g,twist,U,trans,h.symm,swap n b (C j)]
      rfl
    simp_rw [E]
    exact (U.sum_comp (fun v => if v = shift n e (C i) then (1:ℝ) else 0)).trans (by simp)
  have T := sum_congr (s₁:=univ) rfl (fun b _ => (twist j b).sum_comp g)
  rw [sum_comm] at T
  simp only [fixed,sum_const,card_univ,nsmul_eq_mul,mul_one,size,Nat.cast_pow,Nat.cast_ofNat] at T
  rw [eq_div_iff (by positivity),mul_comm]
  exact T.symm

lemma mean_loss (hd : 0 < d) (S : Finset (W n)) (e : W n) :
    ∑ C : Book n d, loss S C e ≤ (Fintype.card (Book n d):ℝ)*(d*(S.card:ℝ)/2^n) := by
  let B := (Fintype.card (Book n d):ℝ)/2^n
  have pair (i j : Fin d) (z : W n) :
      (∑ C : Book n d, if j ≠ i ∧ shift n z (C j) = shift n e (C i) then (1:ℝ) else 0) ≤ B := by
    by_cases h : j = i
    · simp [h,B];positivity
    · simpa [ne_eq,h,B] using (pair_count h z e).le
  have a (i : Fin d) : ∑ C : Book n d, collision S C i e ≤ ∑ _j : Fin d, ∑ _z ∈ S, B := by
    unfold collision
    rw [sum_comm]
    refine sum_le_sum fun j _ => ?_
    rw [sum_comm]
    exact sum_le_sum fun z _ => pair i j z
  unfold loss
  rw [← sum_div,sum_comm]
  refine (div_le_div_of_nonneg_right (sum_le_sum (s:=univ) fun i _ => a i) (by positivity)).trans ?_
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,B]
  have hd' : (0:ℝ)<d := by exact_mod_cast hd
  apply le_of_eq
  field_simp

def weightLoss (p : ℝ) (S : Finset (W n)) (C : Book n d) := ∑ e, mass p n e * loss S C e

theorem good_book (hp : p ∈ Set.Ioo (0:ℝ) 1) (hd : 0 < d) (S : Finset (W n)) :
    ∃ C : Book n d, weightLoss p S C ≤ d*(S.card:ℝ)/2^n := by
  let _ : Nonempty (W n) := Fintype.card_pos_iff.mp (by rw [size];positivity)
  let b := d*(S.card:ℝ)/2^n
  have h : ∑ C : Book n d, weightLoss p S C ≤ ∑ _C : Book n d, b := by
    unfold weightLoss
    rw [sum_comm]
    refine le_trans (b:=∑ e, mass p n e * ((Fintype.card (Book n d):ℝ)*b)) ?_ ?_
    · refine sum_le_sum fun e _ => ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (mean_loss hd S e) (masspos hp n e).le
    · rw [← sum_mul,total_mass,one_mul,sum_const,card_univ,nsmul_eq_mul]
  obtain ⟨C,_,hC⟩ := exists_le_of_sum_le univ_nonempty h
  exact ⟨C,hC⟩

theorem finite_code (hp : p ∈ Set.Ioo (0:ℝ) 1) (hd : 0 < d) (hδ : 0 < δ) (hn : 0 < n) :
    ∃ f, Code (shifted p) n d f ∧
      1-tail p δ n - 2*(d*((typical p δ n).card:ℝ)/2^n) ≤ f ∧ f ≤ 1 := by
  let S := typical p δ n
  obtain ⟨C,hC⟩ := good_book hp hd S
  let P := enc C
  let Q := dec hd C S
  refine ⟨_,⟨hd,P,Q,enc_channel C,dec_channel hd C S,rfl⟩,?_⟩
  rw [words,coded_mix]
  have a (e : W n) : score P Q e ∈ Set.Icc (0:ℝ) 1 :=
    fidelity_bounds (((enc_channel C).compose (validBranch n e)).compose (dec_channel hd C S))
  constructor
  · have g (e : W n) : (if |centered p n e| ≤ n*δ then mass p n e else 0) -
        2*(mass p n e * loss S C e) ≤ mass p n e * score P Q e := by
      have pos := masspos hp n e
      split
      · rename_i he
        have h : e ∈ S := mem_filter.mpr ⟨mem_univ e,he⟩
        have t : 1 - 2*loss S C e ≤ score P Q e := performance hd C S h
        linarith only [mul_le_mul_of_nonneg_left t pos.le]
      · have y : 0 ≤ loss S C e := div_nonneg (sum_nonneg fun i _ => collision_nn S C i e) (by positivity)
        exact (sub_nonpos.mpr (by positivity)).trans (mul_nonneg pos.le (a e).1)
    have y := sum_le_sum (s:=univ) fun e _ => g e
    rw [sum_sub_distrib,← sum_filter,← mul_sum] at y
    exact le_trans (sub_le_sub (concentration hp hδ hn) (mul_le_mul_of_nonneg_left hC (by norm_num))) y
  · refine le_trans (b:=∑ e, mass p n e) ?_ (total_mass p n).le
    exact sum_le_sum fun e _ => mul_le_of_le_one_right (masspos hp n e).le (a e).2

end Quantum.Spin.Coding

end
