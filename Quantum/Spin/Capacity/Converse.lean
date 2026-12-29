import Quantum.Memory.Capacity.CapacityEnvironment
import Quantum.Memory.Capacity.CapacityRate
import Quantum.Spin.Memory.RepeatedTest

/-! # Entanglement transmission and the dephasing converse -/

/-! ## Coding -/

noncomputable section
open Quantum.Sharing Quantum.Capacity Finset Real
open scoped ComplexConjugate
namespace Quantum.Spin.Coding
variable {A B C D E F : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype E] [Fintype F]

omit [Fintype A] in
lemma copies {K : Kernel A B} (h : channel K) (n : ℕ) : channel (uses K n) := by
  induction n with
  | zero => exact unit_double.channel
  | succ n ih => exact h.parallel ih

omit [Fintype A] [Fintype C] [Fintype D] [Fintype F] in
lemma interchange (P : Kernel A B) (Q : Kernel B C) (R : Kernel D E) (S : Kernel E F) :
    compose (parallel P R) (parallel Q S) = parallel (compose P Q) (compose R S) := by
  funext i j x y
  simp only [compose,parallel,Fintype.sum_prod_type,Capacity.expand]
  apply sum_congr rfl;intro b _
  iterate 3 apply sum_congr rfl;intro _ _
  ring

omit [Fintype A] [Fintype C] in
lemma distribute (P : Kernel A B) (Q : Kernel B C) (n : ℕ) :
    uses (compose P Q) n = compose (uses P n) (uses Q n) := by
  induction n with
  | zero => funext i j x y;change (1:ℂ) = ∑ _ : Unit, ∑ _ : Unit, (1:ℂ)*1;simp
  | succ n ih =>
    change parallel (compose P Q) (uses (compose P Q) n) =
      compose (parallel P (uses P n)) (parallel Q (uses Q n))
    rw [ih,interchange]

def Sim (K : Kernel A B) (L : Kernel C D) :=
  ∃ (U : Kernel A C) (V : Kernel D B), channel U ∧ channel V ∧ K = compose (compose U L) V

theorem Sim.code {K : Kernel A B} {L : Kernel C D} (h : Sim K L) {n d : ℕ} {f : ℝ}
    (c : Code K n d f) : Code L n d f := by
  obtain ⟨U,V,u,v,rfl⟩ := h
  obtain ⟨hd,P,Q,p,q,rfl⟩ := c
  refine ⟨hd,_,_,p.compose (copies u n),(copies v n).compose q,?_⟩
  rw [distribute,distribute];simp only [compose_assoc]

theorem Sim.rate {K : Kernel A B} {L : Kernel C D} (h : Sim K L) {r : ℝ}
    (a : Achievable K r) : Achievable L r := by
  obtain ⟨n,d,f,c,k⟩ := a
  exact ⟨n,d,f,fun i => h.code (c i),k⟩

theorem capacity_eq {K : Kernel A B} {L : Kernel C D} (h : Sim K L) (g : Sim L K) :
    quantumCapacity K = quantumCapacity L := by
  have e : Achievable K = Achievable L := funext fun _ => propext ⟨h.rate,g.rate⟩
  unfold quantumCapacity;rw [e]

open Classical in
def route (b : A → B) (e : A → E) : Kernel A B :=
  fun i j x y => if b i = x ∧ b j = y ∧ e i = e j then 1 else 0

omit [Fintype A] in
theorem route_channel (b : A → B) (e : A → E)
    (h : ∀ i j, b i = b j → e i = e j → i = j) : channel (route b e) := by
  classical
  refine ⟨⟨E,inferInstance,fun i x z => if b i = x ∧ e i = z then 1 else 0,?_⟩,?_⟩
  · funext i j x y
    by_cases a : b i = x <;> by_cases g : b j = y <;> simp [route,kraus,a,g,eq_comm]
  · intro i j
    by_cases a : i=j
    · subst j;simp [route]
    · have u (x : B) : ¬(b i=x ∧ b j=x ∧ e i=e j) := fun t => a (h i j (t.1.trans t.2.1.symm) t.2.2)
      simp [route,a,u]

def perm (b : A → A) : Kernel A A := route b (fun _ => ())

theorem perm_channel (b : A → A) (h : Function.Injective b) : channel (perm b) :=
  route_channel _ _ (fun _ _ e _ => h e)

def mix (w : E → ℝ) (T : E → Kernel A B) : Kernel A B :=
  fun i j x y => ∑ z, (w z : ℂ) * T z i j x y

omit [Fintype A] [Fintype B] in
lemma compose_mix {X : Type} [Fintype X] (P : Kernel A X) (w : E → ℝ) (T : E → Kernel X B) :
    compose P (mix w T) = mix w (fun z => compose P (T z)) := by
  funext i j x y
  simp only [compose,mix,mul_sum]
  rw [move_sum,move_sum]
  iterate 3 apply sum_congr rfl; intro _ _
  ring

omit [Fintype A] [Fintype C] in
lemma mix_compose (w : E → ℝ) (T : E → Kernel A B) (Q : Kernel B C) :
    compose (mix w T) Q = mix w (fun z => compose (T z) Q) := by
  funext i j x y
  simp only [compose,mix,sum_mul,mul_sum,mul_assoc]
  rw [move_sum,move_sum]

lemma fidelity_mix (w : E → ℝ) (T : E → Kernel A A) :
    fidelity (mix w T) = ∑ z, w z * fidelity (T z) := by
  unfold fidelity mix
  rw [move_sum,move_sum,Complex.re_sum,sum_div]
  apply sum_congr rfl;intro z _
  simp only [← mul_sum,Complex.re_ofReal_mul,mul_div_assoc]

lemma coded_mix (P : Kernel D A) (w : E → ℝ) (T : E → Kernel A B) (Q : Kernel B D) :
    fidelity (compose (compose P (mix w T)) Q) =
      ∑ z, w z * fidelity (compose (compose P (T z)) Q) := by rw [compose_mix,mix_compose,fidelity_mix]

lemma fidelity_bounds {K : Kernel A A} (h : channel K) : fidelity K ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨⟨Z,_,V,rfl⟩,tp⟩ := h
  unfold fidelity kraus
  rw [trace_sum (fun i z => V i i z)]
  refine ⟨by positivity,?_⟩
  have a (z : Z) : ‖∑ i, V i i z‖^2 ≤ (Fintype.card A:ℝ) * ∑ i, ‖V i i z‖^2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
    simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ : A => (1:ℝ)) (fun i => ‖V i i z‖)
  have b (i : A) : (∑ z, ‖V i i z‖^2) ≤ 1 := by
    rw [← kraus_norm V tp i]
    exact single_le_sum (f:=fun j => ∑ z, ‖V i j z‖^2) (fun _ _ => by positivity) (mem_univ i)
  have c := sum_le_sum (s:=univ) fun z _ => a z
  rw [← mul_sum,sum_comm (s:=(univ : Finset Z)) (t:=(univ : Finset A))] at c
  have y := sum_le_sum (s:=univ) fun i _ => b i
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one] at y
  apply div_le_one_of_le₀ _ (by positivity)
  rw [sq];exact c.trans (mul_le_mul_of_nonneg_left y (by positivity))

end Quantum.Spin.Coding

end

/-! ## Coding Basis -/

noncomputable section
open Quantum.Sharing Quantum.Capacity Finset Real
open scoped ComplexConjugate
namespace Quantum.Spin.Coding

def prob (p : ℝ) (i : Bool) := if i then p else 1-p
def move (e i : Bool) := if e then !i else i
def shifted (p : ℝ) := mix (prob p) (fun e => perm (move e))

def atom (e : Bool) : Kernel Bool Bool := kraus (fun i x (_ : Unit) =>
  Phase.coeff x (if e then Phase.flip (Phase.ket i) else Phase.ket i))
def phase (p : ℝ) := mix (prob p) atom

def halfSign (i j : Bool) : ℂ := if !i && !j then -(↑(√2):ℂ)/2 else (↑(√2):ℂ)/2
def H : Kernel Bool Bool := kraus (fun i x (_ : Unit) => halfSign i x)

lemma sqrt2c : (↑(√2):ℂ)^2 = 2 := by rw [← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)];norm_num

lemma h_entry (i j x y : Bool) : H i j x y =
    if ((!i && !x) = (!j && !y)) then 1/2 else -(1/2) := by
  have a : conj (2:ℂ) = 2 := by rw [show (2:ℂ)=1+1 by norm_num,map_add,map_one]
  cases i <;> cases j <;> cases x <;> cases y <;>
    norm_num [H,kraus,halfSign,a] <;>
    first | linear_combination (1/4:ℂ)*sqrt2c | linear_combination (-1/4:ℂ)*sqrt2c

theorem had_channel : channel H := by
  refine ⟨⟨Unit,inferInstance,fun i x _ => halfSign i x,rfl⟩,?_⟩
  intro i j;cases i <;> cases j <;> norm_num [Fintype.sum_bool,h_entry]

lemma h_involutive : compose H H = identity Bool := by
  funext i j x y
  cases i <;> cases j <;> cases x <;> cases y <;>
    norm_num [compose,Fintype.sum_bool,h_entry,identity,kraus]

lemma id_left {A B : Type} [Fintype A] (P : Kernel A B) : compose (identity A) P = P := by
  classical
  funext i j x y;simp [compose,identity,kraus,ite_mul]

set_option maxHeartbeats 1500000 in
lemma changeBasis (e : Bool) : compose (compose H (atom e)) H = perm (move e) := by
  funext i j x y
  cases e <;> cases i <;> cases j <;> cases x <;> cases y <;>
    norm_num [compose,Fintype.sum_bool,h_entry,atom,kraus,Phase.coeff,Phase.flip,Phase.ket,both,
      perm,route,move]

theorem rotate (p : ℝ) : compose (compose H (phase p)) H = shifted p := by
  rw [phase,compose_mix,mix_compose];simp only [changeBasis,shifted]

theorem basis_capacity (p : ℝ) : quantumCapacity (phase p) = quantumCapacity (shifted p) := by
  refine capacity_eq ⟨H,H,had_channel,had_channel,?_⟩ ⟨H,H,had_channel,had_channel,(rotate p).symm⟩
  rw [← rotate,← compose_assoc,← compose_assoc,h_involutive,id_left,compose_assoc,h_involutive,
    compose_identity]

end Quantum.Spin.Coding

end

/-! ## Coding Converse -/

noncomputable section
open Quantum.Sharing Quantum.Capacity Finset Real
open scoped ComplexConjugate
namespace Quantum.Spin.Coding
variable {A B E F : Type} [Fintype A] [Fintype B] [Fintype E] [Fintype F]

def erase (A : Type) : Kernel A A := route id id

lemma erase_channel (A : Type) [Fintype A] : channel (erase A) :=
  route_channel id id (fun _ _ e _ => e)

lemma erase_parallel (A B : Type) : parallel (erase A) (erase B) = erase (A × B) := by
  classical
  funext i j x y
  simp only [parallel,erase,route,id_eq,Prod.ext_iff]
  split_ifs <;> norm_num
  all_goals tauto

lemma erase_uses (A : Type) (n : ℕ) : uses (erase A) n = erase (Word A n) := by
  induction n with
  | zero =>
    funext i j x y
    change (1:ℂ) = erase Unit i j x y
    simp [erase,route];exact ⟨Subsingleton.elim _ _,Subsingleton.elim _ _⟩
  | succ n ih => rw [uses,ih,erase_parallel];rfl

omit [Fintype A] in
lemma cut (P : Kernel A B) (Q : Kernel B A) (i j x y : A) :
    compose (compose P (erase B)) Q i j x y = ∑ b, P i j b b * Q b b x y := by
  classical
  have h (b c : B) : compose P (erase B) i j b c = if b=c then P i j b b else 0 := by
    simp [compose,erase,route,ite_and,mul_ite,eq_comm]
    split <;> simp_all
  change (∑ b, ∑ c, compose P (erase B) i j b c * Q b c x y) = _
  simp [h,ite_mul]

lemma product_bound (u v : A → ℂ) :
    ‖∑ i, u i * v i‖^2 ≤ (∑ i, ‖u i‖^2) * ∑ i, ‖v i‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_mul]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

lemma cut_bound (U : A → B → E → ℂ) (V : B → A → F → ℂ)
    (p : tracePreserving (kraus U)) (q : tracePreserving (kraus V)) :
    (∑ i, ∑ j, compose (compose (kraus U) (erase B)) (kraus V) i j i j).re ≤ Fintype.card A := by
  have w := trace_sum (fun (i : A) (z : B × E × F) => U i z.1 z.2.1 * V z.1 i z.2.2)
  simp only [Fintype.sum_prod_type,map_mul] at w
  simp only [cut,kraus,Capacity.expand]
  have r (a b c d : ℂ) : a*b*(c*d)=a*c*(b*d) := by ring
  simp only [r (U _ _ _) (conj (U _ _ _)) (V _ _ _) (conj (V _ _ _))]
  rw [w]
  have bnd (b : B) (e : E) : (∑ f, ‖∑ i, U i b e * V b i f‖^2) ≤ ∑ i, ‖U i b e‖^2 := by
    refine (sum_le_sum (s:=univ) fun f _ => product_bound (fun i => U i b e) (fun i => V b i f)).trans ?_
    rw [← mul_sum,sum_comm (s:=(univ : Finset F)),kraus_norm V q,mul_one]
  refine (sum_le_sum (s:=univ) fun b _ => sum_le_sum fun e _ => bnd b e).trans ?_
  have h := sum_congr (s₁:=univ) rfl fun i _ => kraus_norm U p i
  rw [sum_comm] at h
  simp at h
  rw [← h]
  exact le_of_eq (sum_congr rfl fun b _ => sum_comm)

theorem classical_bound {P : Kernel A B} {Q : Kernel B A} (hp : channel P) (hq : channel Q)
    (ha : 0 < Fintype.card A) :
    fidelity (compose (compose P (erase B)) Q) ≤ 1/(Fintype.card A:ℝ) := by
  obtain ⟨⟨E,_,U,rfl⟩,p⟩ := hp
  obtain ⟨⟨F,_,V,rfl⟩,q⟩ := hq
  unfold fidelity
  apply le_trans (div_le_div_of_nonneg_right (cut_bound U V p q) (by positivity))
  exact le_of_eq (by field_simp)

end Quantum.Spin.Coding

end
