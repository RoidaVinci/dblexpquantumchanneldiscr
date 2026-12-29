import Quantum.Foundations.Gram

noncomputable section
open Set Finset
namespace Quantum.Height
variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedAddCommGroup G] [InnerProductSpace ℂ G]

abbrev Space (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] := Submodule ℂ (E →ₗ[ℂ] F)

def matching (A B : Space E F) (H : Submodule ℂ E) :
    Submodule ℂ ((E →ₗ[ℂ] F) × (E →ₗ[ℂ] F)) where
  carrier := {p | p.1 ∈ A ∧ p.2 ∈ B ∧ ∀ x ∈ H, p.1 x = p.2 x}
  zero_mem' := ⟨A.zero_mem,B.zero_mem,fun _ _ => rfl⟩
  add_mem' := by
    rintro a b ⟨la,ra,ea⟩ ⟨lb,rb,eb⟩
    exact ⟨A.add_mem la lb,B.add_mem ra rb,fun x hx => by simp [ea x hx,eb x hx]⟩
  smul_mem' := by
    rintro c a ⟨l,r,e⟩
    exact ⟨A.smul_mem c l,B.smul_mem c r,fun x hx => by simp [e x hx]⟩

def restrict (A B : Space E F) (H : Submodule ℂ E) : Submodule ℂ E where
  carrier := {x | x ∈ H ∧ ∀ p : matching A B H, p.val.1 x = 0}
  zero_mem' := ⟨H.zero_mem,fun p => map_zero _⟩
  add_mem' := by
    rintro x y ⟨a,b⟩ ⟨c,d⟩
    exact ⟨H.add_mem a c,fun p => by rw [map_add,b,d,add_zero]⟩
  smul_mem' := by
    rintro c x ⟨a,b⟩
    exact ⟨H.smul_mem c a,fun p => by rw [map_smul,b,smul_zero]⟩

def level (A B : Space E F) : ℕ → Submodule ℂ E
  | 0 => ⊤
  | n+1 => restrict A B (level A B n)

def HasHeight (A B : Space E F) (h : ℕ) : Prop := IsLeast {j | level A B j = ⊥} h

theorem descending (A B : Space E F) : Antitone (level A B) := by
  exact antitone_nat_of_succ_le (fun _ _ h => h.1)

lemma persist (A B : Space E F) {n : ℕ} (e : level A B (n+1) = level A B n) (k : ℕ) :
    level A B (n+k) = level A B n := by
  induction k with
  | zero => rfl
  | succ k ih => rw [← Nat.add_assoc,level,ih]; exact e

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]

omit [FiniteDimensional ℂ F] in
theorem dichotomy (A B : Space E F) :
    (∃ h ≤ Module.finrank ℂ E, HasHeight A B h) ∨
    ∃ n ≤ Module.finrank ℂ E, level A B n ≠ ⊥ ∧ ∀ k, level A B (n+k) = level A B n := by
  let d := Module.finrank ℂ E
  by_cases e : ∃ h : ℕ, level A B h = ⊥ ∧ h ≤ d
  · let h := Nat.find e
    obtain ⟨u,b⟩ := Nat.find_spec e
    exact Or.inl ⟨h,b,u,fun j hj => by
      by_cases l : j ≤ d
      · exact Nat.find_min' e ⟨hj,l⟩
      · exact b.trans (le_of_not_ge l)⟩
  right
  by_contra! bad
  have step (n : ℕ) (l : n ≤ d) : level A B (n+1) < level A B n := by
    apply lt_of_le_of_ne (descending A B (Nat.le_succ n))
    intro h
    obtain ⟨k,hk⟩ := bad n l (fun v => e ⟨n,v,l⟩)
    exact hk (persist A B h k)
  have drop (n : ℕ) (l : n ≤ d+1) : Module.finrank ℂ (level A B n) + n ≤ d := by
    induction n with
    | zero => exact Submodule.finrank_le _
    | succ n ih =>
      have v := Submodule.finrank_lt_finrank_of_lt (step n (by omega))
      specialize ih (by omega)
      omega
  have := drop (d+1) le_rfl
  omega

def Row (A B : Space E F) (h : ℕ) :=
  Σ j : Fin h, Fin (Module.finrank ℂ (matching A B (level A B j)))

instance rowsFinite (A B : Space E F) (h : ℕ) : Fintype (Row A B h) := by
  unfold Row
  infer_instance

def grade {A B : Space E F} {h : ℕ} (i : Row A B h) := i.1.val

def lifted {A B : Space E F} {h : ℕ} (i : Row A B h) : matching A B (level A B (grade i)) :=
  Module.finBasis ℂ (matching A B (level A B i.1.val)) i.2

def left {A B : Space E F} {h : ℕ} (i : Row A B h) := (lifted i).val.1
def right {A B : Space E F} {h : ℕ} (i : Row A B h) := (lifted i).val.2

theorem basis_kernel {A B : Space E F} {h : ℕ} (x : E) {n : ℕ} (b : n ≤ h)
    (zero : ∀ i : Row A B h, grade i < n → left i x = 0) : x ∈ level A B n := by
  induction n with
  | zero => exact Submodule.mem_top
  | succ n ih =>
    refine ⟨ih (by omega) (fun i hi => zero i (by omega)),?_⟩
    let D := matching A B (level A B n)
    let ev : D →ₗ[ℂ] F := { toFun := fun z => z.val.1 x
                            map_add' := by intros; rfl
                            map_smul' := by intros; rfl }
    have hv : ev = 0 := by
      apply (Module.finBasis ℂ D).ext
      intro k
      exact zero ⟨⟨n,b⟩,k⟩ (Nat.lt_succ_self _)
    intro z
    exact LinearMap.congr_fun hv z

theorem separate {A B : Space E F} {h : ℕ} (z : level A B h = ⊥) (x : E)
    (e : ∀ i : Row A B h, left i x = 0) : x = 0 := by
  have a := basis_kernel x (le_refl h) (A := A) (B := B) (fun i _ => e i)
  rwa [z,Submodule.mem_bot] at a

theorem triangular {A B : Space E F} {h : ℕ} (i : Row A B h) (x : E)
    (e : ∀ j : Row A B h, grade j < grade i → left j x = 0) : left i x = right i x :=
  (lifted i).property.2.2 x (basis_kernel x i.1.isLt.le e)

theorem factor_estimate {V : Type} [AddCommGroup V] [Module ℂ V]
    (f : V →ₗ[ℂ] F) (g : V →ₗ[ℂ] G) (h : ∀ x, f x = 0 → g x = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, ‖g x‖^2 ≤ C*‖f x‖^2 := by
  obtain ⟨r,hr⟩ := LinearMap.exists_rightInverse_of_surjective f.rangeRestrict f.range_rangeRestrict
  let T := LinearMap.toContinuousLinearMap (g.comp r)
  refine ⟨‖T‖^2+1,by positivity,fun x => ?_⟩
  have e : T (f.rangeRestrict x) = g x := by
    change g (r (f.rangeRestrict x)) = g x
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply h
    rw [map_sub,sub_eq_zero]
    exact congrArg Subtype.val (LinearMap.congr_fun hr (f.rangeRestrict x))
  have l : ‖g x‖ ≤ ‖T‖*‖f x‖ := by rw [← e]; exact T.le_opNorm _
  have m := pow_le_pow_left₀ (norm_nonneg _) l 2
  rw [mul_pow] at m
  linarith [sq_nonneg ‖f x‖]

end Quantum.Height
