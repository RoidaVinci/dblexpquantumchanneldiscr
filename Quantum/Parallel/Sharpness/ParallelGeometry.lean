import Quantum.Parallel.Sharpness.ParallelChannel

noncomputable section
open Finset Quantum.Individual Quantum.Height
open scoped InnerProductSpace ComplexConjugate
namespace Quantum.Parallel.Measurement
variable {h d : ℕ} (D : Remainder h d)

theorem left_form {T : Vec h →ₗ[ℂ] Out h} (t : T ∈ space (first h)) :
    (∀ x, T x none = 0) ∧ ∃ a : Letter h → ℂ, ∀ x i, T x (some i) = a i*x i := by
  induction t using Submodule.span_induction with
  | mem T t =>
    obtain ⟨i,rfl⟩ := t
    refine ⟨by simp,fun j => if j = i then 1 else 0,fun x j => ?_⟩
    by_cases e : j = i <;> simp [e]
  | zero => exact ⟨by simp,0,by simp⟩
  | add U V _ _ u v =>
    obtain ⟨l,a,p⟩ := u
    obtain ⟨r,b,q⟩ := v
    exact ⟨by simp [l,r],a+b,by simp [p,q,add_mul]⟩
  | smul c U _ u =>
    obtain ⟨l,a,p⟩ := u
    exact ⟨by simp [l],c • a,by simp [p,mul_assoc]⟩

theorem right_form {S : Vec h →ₗ[ℂ] Out h} (s : S ∈ space (second D)) :
    ∃ b : Letter h → ℂ, ∀ x i, S x (some i) = b i*mixed x i := by
  induction s using Submodule.span_induction with
  | mem S s =>
    obtain ⟨i,rfl⟩ := s
    cases i with
    | inl i =>
      refine ⟨fun j => if j = i then 1 else 0,fun x j => ?_⟩
      by_cases e : j = i <;> simp [e]
    | inr i => exact ⟨0,by simp⟩
  | zero => exact ⟨0,by simp⟩
  | add U V _ _ u v =>
    obtain ⟨a,p⟩ := u
    obtain ⟨b,q⟩ := v
    exact ⟨a+b,by simp [p,q,add_mul]⟩
  | smul c U _ u =>
    obtain ⟨a,p⟩ := u
    exact ⟨c • a,by simp [p,mul_assoc]⟩

theorem levels (n : ℕ) (x : Vec h) :
    x ∈ level (space (first h)) (space (second D)) n ↔ ∀ i : Letter h, i.val < n → x i = 0 := by
  induction n generalizing x with
  | zero => simp [level]
  | succ n ih =>
    rw [level]
    let H := level (space (first h)) (space (second D)) n
    constructor
    · intro hx j hj
      by_cases l : j.val < n
      · exact (ih x).mp hx.1 j l
      have e : j.val = n := by omega
      let T := (1/3:ℂ) • (first h).A j
      let S := (second D).A (.inl j)
      have same : ∀ y ∈ H, T y = S y := by
        intro y hy
        have m := mixed_restrict j y (e.symm ▸ (ih y).mp hy)
        ext i
        simp [T,S,m]
      have k : T x = 0 := hx.2 ⟨(T,S),Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩),
        Submodule.subset_span ⟨.inl j,rfl⟩,same⟩
      have a := congrArg (fun z : Out h => z (some j)) k
      simpa [T] using a
    · intro z
      refine ⟨(ih x).mpr fun i hi => z i (by omega),?_⟩
      rintro ⟨⟨T,S⟩,t,s,e⟩
      change T x = 0
      change ∀ x ∈ H, T x = S x at e
      obtain ⟨empty,a,A⟩ := left_form (T := T) t
      obtain ⟨b,B⟩ := right_form D (S := S) s
      ext i
      cases i with
      | none => exact empty x
      | some i =>
        rw [A]
        by_cases l : i.val < n+1
        · rw [z i l,mul_zero];rfl
        let j : Letter h := ⟨n,by omega⟩
        have ji : j.val < i.val := by change n < i.val;omega
        have bmem : basis j ∈ H := by
          apply (ih _).mpr
          intro k hk
          have ne : k ≠ j := by intro eq;subst k;exact (lt_irrefl n) hk
          simp [ne]
        have q := congrArg (fun y : Out h => y (some i)) (e _ bmem)
        have pos : 0 < row (standard h) i j := by
          rw [row,if_pos ji.le,standard]
          exact div_pos (by norm_num) (fact_pos _)
        have ne : i ≠ j := fun eq => ji.ne (congrArg Fin.val eq.symm)
        change T (basis j) (some i) = S (basis j) (some i) at q
        rw [A,B,basis_apply,if_neg ne,mul_zero,mixed_basis] at q
        have bi := (mul_eq_zero.mp q.symm).resolve_right (Complex.ofReal_ne_zero.mpr pos.ne')
        rw [← A,e x ((ih x).mpr fun k hk => z k (by omega)),B,bi,zero_mul]
        rfl

theorem height : HasHeight (space (first h)) (space (second D)) (h+1) := by
  have u : level (space (first h)) (space (second D)) =
      level (leftSpan h) (rightSpan ⊥) := by
    funext n
    ext x
    rw [levels,Parallel.levels]
  unfold HasHeight
  rw [u]
  exact exact_height _

theorem exclude (hh : 0 < h) : LinearMap.id ∉ crossSpan (space (first h)) (space (second D)) := by
  let i : Letter h := ⟨1,by omega⟩
  have e : ∀ f ∈ crossSpan (space (first h)) (space (second D)),
      ⟪basis i,f (basis 0)⟫_ℂ = ⟪basis i,f (basis i)⟫_ℂ := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨⟨T,S⟩,rfl⟩ := hf
      obtain ⟨z,a,A⟩ := left_form T.property
      obtain ⟨b,B⟩ := right_form D S.property
      simp only [LinearMap.comp_apply,LinearMap.adjoint_inner_right,PiLp.inner_apply,
        Fintype.sum_option,RCLike.inner_apply,z,A,B]
      norm_num [mixed_basis,row,standard,i,mul_ite,ite_mul,apply_ite]
    | zero => simp
    | add A B _ _ a b => simp only [LinearMap.add_apply,inner_add_right,a,b]
    | smul r A _ a => simp only [LinearMap.smul_apply,inner_smul_right,a]
  intro u
  have q := e _ u
  have hi : i ≠ 0 := by intro t;have := congrArg Fin.val t;norm_num [i] at this
  simp only [LinearMap.id_apply,basis_dot,if_neg hi] at q
  exact zero_ne_one q

end Quantum.Parallel.Measurement
