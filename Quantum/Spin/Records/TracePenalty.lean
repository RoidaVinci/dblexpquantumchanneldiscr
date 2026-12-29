import Quantum.Spin.Records.FourOutcomes

/-! # The price of keeping distinguishable records -/

noncomputable section
open Real Finset Set Quantum.Spin.Spectral
namespace Quantum.Spin.Raw
variable {H G K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {D : Optics} {n : ℕ}

def observer (T : Prep H G) (z : H) : Fin 3 → G := ![T.c z,T.b z,T.a z]

lemma outer_gain (T : Prep H G) (V : G →ₗᵢ[ℂ] Double K) (x y : H) :
    Spectral.gain V (observer T (x+y)) (observer T (x-y)) = outside T V x y := by
  simp only [Spectral.gain,observer,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,
    Matrix.cons_val_zero,Matrix.cons_val_succ,map_add,map_sub,outside,bias,vote]
  ring

lemma conserve (D : Optics) (T : Prep H G) (x y : H) :
    (∑ l, ∑ j, (‖part D T l j x y‖^2+‖part D T l j y x‖^2)) = ‖x‖^2+‖y‖^2 := by
  rw [Fintype.sum_bool,sum_add_distrib,sum_add_distrib,part_a,part_a,part_b,part_b]
  simpa only [Prep.A_sq,Prep.B_sq] using T.conserve D x y

lemma cone_sum {p m d : Bool → Bool → ℝ} (h : ∀ l j, Cone (p l j) (m l j) (d l j)) :
    Cone (∑ l, ∑ j, p l j) (∑ l, ∑ j, m l j) (∑ l, ∑ j, d l j) :=
  cone_bool (fun l => cone_bool (h l))

variable [FiniteDimensional ℂ G]
def external (T : Prep H G) (x y : H) := distance (observer T (x+y)) (observer T (x-y))
def missing (D : Optics) (T : Prep H G) (x y : H) :=
  ∑ l, distance (fun j => row D T true l j (x+y)) (fun j => row D T false l j (x-y))
def full (D : Optics) (T : Prep H G) (x y : H) :=
  ∑ l, ∑ j, distance (fun _ : Unit => row D T true l j (x+y)) (fun _ : Unit => row D T false l (!j) (x-y))

omit [FiniteDimensional ℂ G] in
lemma erased_gain (D : Optics) (T : Prep H G) (x y : H) (V : Bool → G →ₗᵢ[ℂ] Double K) :
    erased D T V x y = ∑ l, Spectral.gain (V l) (fun j => row D T true l j (x+y))
      (fun j => row D T false l j (x-y)) := by
  simp only [erased,Spectral.gain,← sum_div,sum_sub_distrib]

omit [FiniteDimensional ℂ G] in
lemma raw_gain (D : Optics) (T : Prep H G) (x y : H) (V : Bool → Bool → G →ₗᵢ[ℂ] Double K) :
    flipped D T V x y = ∑ l, ∑ j, Spectral.gain (V l j) (fun _ : Unit => row D T true l j (x+y))
      (fun _ : Unit => row D T false l (!j) (x-y)) := by simp [flipped,Spectral.gain]

theorem order (D : Optics) (T : Prep H G) (x y : H) :
    external T x y ≤ missing D T x y ∧ missing D T x y ≤ full D T x y := by
  constructor
  · rw [external,← attained,outer_gain,← no_letter_needed D,erased_gain]
    exact sum_le_sum fun _ _ => Spectral.upper _ _ _
  · let V := fun l => optimal (fun j => row D T true l j (x+y)) (fun j => row D T false l j (x-y))
    have e : erased D T V x y = missing D T x y := by simp only [erased_gain,V,attained,missing]
    rw [← e,← ignore_sign,raw_gain]
    exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => Spectral.upper _ _ _

theorem full_cone (D : Optics) (T : Prep H G) (x y : H) :
    Cone (‖x‖^2+‖y‖^2-T.loss x y) (T.loss x y) (full D T x y) := by
  let V := fun l j => optimal (fun _ : Unit => row D T true l j (x+y)) (fun _ : Unit => row D T false l (!j) (x-y))
  have h := flipped_cone D T V x y
  simpa only [raw_gain,V,attained,full] using h

/-- The distance of the classical history is the sum of the distances of
its subnormalized blocks. The three readings differ in which registers survive. -/
inductive Access | outside | erased | reversed

def measure (a : Access) (D : Optics) (T : Prep H G) (x y : H) : ℝ := match a with
  | .outside => external T x y
  | .erased => missing D T x y
  | .reversed => full D T x y

lemma measure_cone (a : Access) (D : Optics) (T : Prep H G) (x y : H) :
    Cone (‖x‖^2+‖y‖^2-T.loss x y) (T.loss x y) (measure a D T x y) := by
  have h := full_cone D T x y
  obtain ⟨u,v⟩ := order D T x y
  have k : 0 ≤ external T x y := by unfold external distance;positivity
  have e : measure a D T x y ∈ Icc (external T x y) (full D T x y) := by
    cases a with
    | outside => exact ⟨le_rfl,u.trans v⟩
    | erased => exact ⟨u,v⟩
    | reversed => exact ⟨u.trans v,le_rfl⟩
  exact ⟨h.hp,h.hm,(pow_le_pow_left₀ (k.trans e.1) e.2 2).trans h.sq⟩

inductive Trace {D : Optics} (a : Access) : {H : Type} → [NormedAddCommGroup H] →
    [InnerProductSpace ℂ H] → {n : ℕ} → Raw D H n → H → H → ℕ → ℝ → Prop
  | here {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]
      {n : ℕ} {T : Prep H G} {F : Bool → Bool → Raw D G n} {x y : H} :
      Trace a (.call T F) x y 0 (measure a D T x y)
  | later {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [NormedAddCommGroup G] [InnerProductSpace ℂ G] {n i : ℕ} {T : Prep H G}
      {F : Bool → Bool → Raw D G n} {x y : H} {d : Bool → Bool → ℝ}
      (children : ∀ l j, Trace a (F l j) (part D T l j x y) (part D T l j y x) i (d l j)) :
      Trace a (.call T F) x y (i+1) (∑ l, ∑ j, d l j)

variable {a : Access} {C : Raw D H n} {i : ℕ} {d : ℝ} {x y : H}

theorem Trace.cone (h : Trace a C x y i d) :
    Cone (‖x‖^2+‖y‖^2-C.defect x y i) (C.defect x y i) d := by
  induction h with
  | here => exact measure_cone _ _ _ _ _
  | @later H G _ _ _ _ n i T F x y d _ ih =>
    have k := cone_sum ih
    simp only [sum_sub_distrib,conserve] at k
    exact k

theorem trace_penalty (C : Raw D H n) (x : H) (hx : ‖x‖=1) (a : Access) (d : ℕ → ℝ)
    (h : ∀ i < n, Trace a C x 0 i (d i)) :
    1 + D.t/D.r*(∑ i ∈ range n, (1-√(1-(d i)^2))) ≤ C.error x 0 / 2 / Circuit.optimum D n := by
  have z (i : ℕ) (hi : i ∈ range n) : 1-√(1-(d i)^2) ≤ 2*C.defect x 0 i := by
    apply Circuit.price (C.pos x 0 i)
    left;simpa [hx] using (h i (mem_range.mp hi)).cone.sq
  have g := sum_le_sum z
  rw [← mul_sum] at g
  have op : 0 < Circuit.optimum D n := half_pos (sheet D n).pos
  rw [le_div_iff₀ op,mul_comm]
  refine le_trans ?_ (C.penalty x hx)
  apply mul_le_mul_of_nonneg_left _ op.le
  apply add_le_add le_rfl
  exact (mul_le_mul_of_nonneg_left g (div_nonneg D.ht.le D.hr.le)).trans_eq (by ring)

theorem trace_zero (hx : ‖x‖=1) (he : C.error x 0 / 2 = Circuit.optimum D n) (hi : i < n)
    (h : Trace a C x 0 i d) : d = 0 := by
  have k := h.cone.sq
  rw [C.optimal_zero x hx he hi,mul_zero] at k
  exact sq_eq_zero_iff.mp (le_antisymm k (sq_nonneg _))

def FiniteRef : {H : Type} → [NormedAddCommGroup H] → [InnerProductSpace ℂ H] →
    {n : ℕ} → Raw D H n → Prop
  | _,_,_,_,@Raw.read _ _ _ _ _ _ _ _ => True
  | _,_,_,_,@Raw.call _ _ _ G _ _ _ _ _ F => FiniteDimensional ℂ G ∧ ∀ l j, FiniteRef (F l j)

theorem trace_exists (C : Raw D H n) (fin : C.FiniteRef) (a : Access) (x y : H) (i : ℕ) (hi : i < n) :
    ∃ d, Trace a C x y i d := by
  induction C generalizing i with
  | read => omega
  | @call n H G _ _ _ _ T F ih =>
    rw [FiniteRef] at fin
    cases i with
    | zero =>
      let _ := fin.1
      exact ⟨_,.here⟩
    | succ i =>
      choose d h using fun l j => ih l j (fin.2 l j) (part D T l j x y) (part D T l j y x) i (by omega)
      exact ⟨_,.later h⟩

theorem all_readings (C : Raw D H n) (fin : C.FiniteRef) (a : Access) (x : H) (hx : ‖x‖ = 1) :
    ∃ d : ℕ → ℝ, (∀ i < n, Trace a C x 0 i (d i)) ∧
      1 + D.t/D.r*(∑ i ∈ range n, (1-√(1-(d i)^2))) ≤ C.error x 0 / 2 / Circuit.optimum D n ∧
      (C.error x 0 / 2 = Circuit.optimum D n → ∀ i < n, d i = 0) := by
  choose d h using fun i : Fin n => C.trace_exists fin a x 0 i i.isLt
  let f (i : ℕ) := if hi : i < n then d ⟨i,hi⟩ else 0
  have k (i : ℕ) (hi : i < n) : Trace a C x 0 i (f i) := by
    rw [show f i = d ⟨i,hi⟩ from dif_pos hi];exact h ⟨i,hi⟩
  exact ⟨f,k,C.trace_penalty x hx a f k,fun e i hi => trace_zero hx e hi (k i hi)⟩

end Quantum.Spin.Raw
