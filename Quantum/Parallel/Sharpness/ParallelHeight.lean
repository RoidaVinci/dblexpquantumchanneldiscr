import Quantum.Parallel.Sharpness.ParallelValid
import Quantum.Adaptive.Height.Height
import Mathlib.Analysis.InnerProductSpace.Adjoint

noncomputable section
open Finset Quantum.Height
open scoped InnerProductSpace ComplexConjugate
namespace Quantum.Parallel

abbrev Vec (h : ℕ) := EuclideanSpace ℂ (Fin (h+1))
abbrev Family (h : ℕ) := Space (Vec h) (Double (Vec h))

variable {h n : ℕ}

def mixed (x : Vec h) (i : Fin (h+1)) : ℂ := ∑ j, (row (standard h) i j:ℂ)*x j
def basis (i : Fin (h+1)) : Vec h := WithLp.toLp 2 (fun j => if j = i then 1 else 0)

@[simp] lemma basis_apply (i j : Fin (h+1)) : basis i j = if j = i then 1 else 0 := rfl

@[simp] lemma mixed_basis (i j : Fin (h+1)) : mixed (basis j) i = (row (standard h) i j:ℂ) := by
  simp [mixed]

def diag (a : Fin (h+1) → ℂ) : Vec h →ₗ[ℂ] Double (Vec h) where
  toFun x := both (WithLp.toLp 2 (fun i => a i*x i)) 0
  map_add' := by
    intro x y
    apply WithLp.ofLp_injective 2
    simp [both]
    ext i; simp [mul_add]
  map_smul' := by
    intro c x
    apply WithLp.ofLp_injective 2
    simp [both]
    ext i; simp [mul_left_comm]

def tri (a : Fin (h+1) → ℂ) : Vec h →ₗ[ℂ] Double (Vec h) where
  toFun x := both (WithLp.toLp 2 (fun i => a i*mixed x i)) 0
  map_add' := by
    intro x y
    apply WithLp.ofLp_injective 2
    simp [both]
    ext i; simp [mixed,mul_add,sum_add_distrib]
  map_smul' := by
    intro c x
    apply WithLp.ofLp_injective 2
    simp [both]
    ext i; simp [mixed,mul_left_comm,mul_sum]

lemma out_ext {x y : Double (Vec h)} (a : ∀ i, x.fst i = y.fst i)
    (b : ∀ i, x.snd i = y.snd i) : x = y := by
  apply WithLp.ofLp_injective 2
  exact Prod.ext (by ext i;exact a i) (by ext i;exact b i)

attribute [local ext] out_ext

def leftSpan (h : ℕ) : Family h where
  carrier := {T | ∃ a, T = diag a}
  zero_mem' := ⟨fun _ => 0,by ext <;> simp [diag,both]⟩
  add_mem' := by
    rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨a+b,by ext <;> simp [diag,both,add_mul]⟩
  smul_mem' := by
    rintro c _ ⟨a,rfl⟩
    exact ⟨c • a,by ext <;> simp [diag,both,mul_assoc]⟩

/-- Unmatched Kraus operators may have arbitrary support on the second output flag. -/
def rightSpan (R : Space (Vec h) (Vec h)) : Family h where
  carrier := {T | ∃ (b : Fin (h+1) → ℂ) (U : Vec h →ₗ[ℂ] Vec h), U ∈ R ∧
    ∀ x, T x = both (WithLp.toLp 2 (fun i => b i*mixed x i)) (U x)}
  zero_mem' := ⟨fun _ => 0,0,R.zero_mem,by intro x;ext <;> simp [both]⟩
  add_mem' := by
    rintro A B ⟨a,U,u,p⟩ ⟨b,V,v,q⟩
    exact ⟨a+b,U+V,R.add_mem u v,by intro x;ext <;> simp [p,q,both,add_mul]⟩
  smul_mem' := by
    rintro c A ⟨a,U,u,p⟩
    exact ⟨c • a,c • U,R.smul_mem c u,by intro x;ext <;> simp [p,both,mul_assoc]⟩

lemma diag_mem (a : Fin (h+1) → ℂ) : diag a ∈ leftSpan h := ⟨a,rfl⟩
lemma tri_mem (R : Space (Vec h) (Vec h)) (a : Fin (h+1) → ℂ) : tri a ∈ rightSpan R :=
  ⟨a,0,R.zero_mem,fun _ => rfl⟩

lemma mixed_restrict (i : Fin (h+1)) (x : Vec h) (e : ∀ j : Fin (h+1), j.val < i.val → x j = 0) :
    mixed x i = (1/3:ℂ)*x i := by
  unfold mixed
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · norm_num [row,standard]
  · intro j _ ne
    by_cases z : j.val ≤ i.val
    · rw [e j (lt_of_le_of_ne z (fun t => ne (Fin.ext t))),mul_zero]
    · simp [row,z]

theorem levels (R : Space (Vec h) (Vec h)) (n : ℕ) (x : Vec h) :
    x ∈ Height.level (leftSpan h) (rightSpan R) n ↔ ∀ j : Fin (h+1), j.val < n → x j = 0 := by
  induction n generalizing x with
  | zero => simp [Height.level]
  | succ n ih =>
    rw [Height.level]
    constructor
    · intro hx j hj
      by_cases l : j.val < n
      · exact (ih x).mp hx.1 j l
      have e : j.val = n := by omega
      let a : Fin (h+1) → ℂ := fun i => if i = j then 1/3 else 0
      let b : Fin (h+1) → ℂ := fun i => if i = j then 1 else 0
      have same : ∀ y ∈ Height.level (leftSpan h) (rightSpan R) n, diag a y = tri b y := by
        intro y hy
        apply out_ext
        · intro i
          change a i*y i = b i*mixed y i
          by_cases k : i = j
          · subst i
            rw [mixed_restrict j y (e.symm ▸ (ih y).mp hy)]
            simp [a,b]
          · simp [a,b,k]
        · exact fun _ => rfl
      have killed : diag a x = 0 := hx.2 ⟨(diag a,tri b),diag_mem a,tri_mem R b,same⟩
      have t := congrArg (fun z : Double (Vec h) => z.fst j) killed
      change a j*x j = 0 at t
      simpa [a] using t
    · intro z
      refine ⟨(ih x).mpr fun i hi => z i (by omega),?_⟩
      rintro ⟨⟨T,S⟩,⟨a,t⟩,⟨b,U,m,p⟩,e⟩
      change T x = 0
      change T = diag a at t
      change ∀ x ∈ Height.level (leftSpan h) (rightSpan R) n, T x = S x at e
      change ∀ x, S x = _ at p
      rw [t] at e ⊢
      apply out_ext
      · intro i
        change a i*x i = 0
        by_cases l : i.val < n+1
        · rw [z i l,mul_zero]
        let j : Fin (h+1) := ⟨n,by omega⟩
        have ji : j.val < i.val := by change n < i.val;omega
        have bmem : basis j ∈ Height.level (leftSpan h) (rightSpan R) n := by
          apply (ih _).mpr
          intro k hk
          have ne : k ≠ j := by intro eq;subst k;exact (lt_irrefl n) hk
          simp [ne]
        have q : a i*basis j i = b i*mixed (basis j) i := by
          have w : diag a (basis j) = S (basis j) := e _ bmem
          rw [p] at w
          exact congrArg (fun z : Double (Vec h) => z.fst i) w
        have pos : 0 < row (standard h) i j := by
          rw [row,if_pos ji.le,standard]
          exact div_pos (by norm_num) (fact_pos _)
        have ne : i ≠ j := fun eq => ji.ne (congrArg Fin.val eq.symm)
        rw [basis_apply,if_neg ne,mul_zero,mixed_basis] at q
        have bi := (mul_eq_zero.mp q.symm).resolve_right (Complex.ofReal_ne_zero.mpr pos.ne')
        have w : diag a x = S x := e _ ((ih x).mpr fun k hk => z k (by omega))
        rw [p] at w
        have eq : a i*x i = b i*mixed x i := congrArg (fun z : Double (Vec h) => z.fst i) w
        rw [eq,bi,zero_mul]
      · exact fun _ => rfl

theorem exact_height (R : Space (Vec h) (Vec h)) :
    HasHeight (leftSpan h) (rightSpan R) (h+1) := by
  constructor
  · apply eq_bot_iff.mpr
    intro x hx
    rw [Submodule.mem_bot]
    ext j
    exact (levels R _ x).mp hx j j.isLt
  · intro n hn
    change Height.level (leftSpan h) (rightSpan R) n = ⊥ at hn
    by_contra! e
    let i : Fin (h+1) := ⟨n,e⟩
    have v : basis i ∈ Height.level (leftSpan h) (rightSpan R) n := by
      apply (levels R _ _).mpr
      intro j hj
      have ne : j ≠ i := by intro eq;subst j;exact (lt_irrefl n) hj
      simp [ne]
    rw [hn,Submodule.mem_bot] at v
    have f := congrArg (fun y : Vec h => y i) v
    simp at f

def crosses (R : Space (Vec h) (Vec h)) := Submodule.span ℂ (Set.range
  fun p : leftSpan h × rightSpan R => (LinearMap.adjoint p.1.val).comp p.2.val)

lemma diag_basis (a : Fin (h+1) → ℂ) (i : Fin (h+1)) (x : Double (Vec h)) :
    ⟪diag a (basis i),x⟫_ℂ = x.fst i * conj (a i) := by
  rw [WithLp.prod_inner_apply]
  change ⟪WithLp.toLp 2 (fun j => a j*basis i j),x.fst⟫_ℂ + ⟪(0:Vec h),x.snd⟫_ℂ = _
  simp [PiLp.inner_apply,RCLike.inner_apply,apply_ite]

lemma basis_dot (i j : Fin (h+1)) : ⟪basis i,basis j⟫_ℂ = if i = j then 1 else 0 := by
  simp [PiLp.inner_apply,RCLike.inner_apply,apply_ite,eq_comm]

theorem identity_excluded (hh : 0 < h) (R : Space (Vec h) (Vec h)) :
    LinearMap.id ∉ crosses R := by
  let i : Fin (h+1) := ⟨1,by omega⟩
  have e : ∀ f ∈ crosses R,
      ⟪basis i,f (basis 0)⟫_ℂ = ⟪basis i,f (basis i)⟫_ℂ := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨⟨T,S⟩,rfl⟩ := hf
      obtain ⟨a,ha⟩ := T.property
      obtain ⟨b,U,_,hb⟩ := S.property
      simp only [LinearMap.comp_apply,LinearMap.adjoint_inner_right,ha,hb,diag_basis]
      norm_num [both,mixed_basis,row,standard,i]
    | zero => simp
    | add A B _ _ a b => simp only [LinearMap.add_apply,inner_add_right,a,b]
    | smul r A _ a => simp only [LinearMap.smul_apply,inner_smul_right,a]
  intro c
  have q := e _ c
  have hi : i ≠ 0 := by intro t;have := congrArg Fin.val t;norm_num [i] at this
  simp only [LinearMap.id_apply,basis_dot,if_neg hi] at q
  exact zero_ne_one q

/-- The alphabet size and height are both h+1. The unmatched flag space is arbitrary. -/
theorem sharp_family (hh : 0 < h) (R : Space (Vec h) (Vec h)) :
    HasHeight (leftSpan h) (rightSpan R) (h+1) ∧ LinearMap.id ∉ crosses R ∧
    ∀ n : ℕ, 0 < n → ∃ x : Word h n → ℝ, (∑ t, (x t)^2) = 1 ∧
      0 < risk (standard h) x ∧
      2*h*n*Real.log n - loss h*n ≤ -Real.log (risk (standard h) x) :=
  ⟨exact_height R,identity_excluded hh R,fun _ hn =>
    achievable (by norm_num [standard]) (by norm_num [standard]) hn⟩

end Quantum.Parallel
