import Quantum.Examples.FlagDetector.Flags

noncomputable section
open Set
namespace Quantum.Height
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- Equal, nonzero squared norms allow a common rescaling to two unit probes. -/
def deficits (A B : Space E F) (δ : ℝ) : Set ℝ :=
  {v | ∃ (K : Type) (_ : Fintype K) (x y : K → E), 0 < mass x ∧ mass x = mass y ∧
    feasible A B δ x y ∧ mass (x-y) = 2*v*mass x}

def gain (A B : Space E F) (s : ℝ) : ℝ := 1 - sInf (deficits A B (1-s))

lemma deficits_nn (A B : Space E F) (δ : ℝ) : 0 ∈ lowerBounds (deficits A B δ) := by
  rintro v ⟨K,f,x,y,p,_,_,e⟩
  have h := mass_nn (x-y)
  rw [e] at h
  exact le_of_mul_le_mul_right (by linarith only [h]) p

lemma deficit_eq (A B : Space E F) (δ : ℝ) :
    1-gain A B (1-δ) = sInf (deficits A B δ) := by simp [gain]

lemma deficit_le {A B : Space E F} {δ v : ℝ} (h : v ∈ deficits A B δ) :
    1-gain A B (1-δ) ≤ v := by
  rw [deficit_eq]
  exact csInf_le ⟨0,deficits_nn _ _ _⟩ h

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]

theorem height_power {A B : Space E F} {d : ℕ} (h : HasHeight A B (d+1)) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ δ ∈ Icc (0:ℝ) (1/2),
    a*δ^(d+1) ≤ 1-gain A B (1-δ) ∧ 1-gain A B (1-δ) ≤ b*δ^(d+1) := by
  have ne : level A B d ≠ ⊥ := fun e => Nat.not_succ_le_self d (h.2 e)
  obtain ⟨M,p,low⟩ := height_lower (A := A) (B := B) (d := d) h.1
  obtain ⟨N,q,up⟩ := height_upper ne
  refine ⟨1/(2*M),N/2,by positivity,by positivity,fun δ hδ => ?_⟩
  obtain ⟨K,f,x,y,r,e,l,u⟩ := up δ hδ
  let v := mass (x-y)/(2*mass x)
  have e' : mass (x-y) = 2*v*mass x := by unfold v; field_simp
  have hv : v ∈ deficits A B δ := ⟨K,f,x,y,r,e,l,e'⟩
  constructor
  · rw [deficit_eq]
    apply le_csInf ⟨v,hv⟩
    rintro w ⟨J,g,a,b,t,_,m,k⟩
    have z := low J a b δ ⟨hδ.1,by linarith [hδ.2]⟩ m
    rw [k] at z
    field_simp
    exact le_of_mul_le_mul_right (by linarith only [z]) t
  · refine (deficit_le hv).trans ?_
    rw [e'] at u
    exact le_of_mul_le_mul_right (by linarith only [u]) r

theorem stable_perfect {A B : Space E F} {n : ℕ} (p : level A B n ≠ ⊥)
    (e : level A B (n+1) = level A B n) :
    ∃ δ ∈ Ioc (0:ℝ) 1, 0 ∈ deficits A B δ ∧ gain A B (1-δ) = 1 := by
  obtain ⟨C,c,h⟩ := tag_estimate A B n
  rw [e] at h
  let x := tags (level A B n)
  let δ := 1/(C+1)
  have f : feasible A B δ x x := by
    intro a ha b hb
    change δ * signal x a b ≤ diff x a b
    unfold δ
    rw [one_div,inv_mul_le_iff₀ (by positivity)]
    exact (h a ha b hb).trans (by nlinarith [diff_nn x a b])
  have z : 0 ∈ deficits A B δ :=
    ⟨_,inferInstance,x,x,tags_pos _ p,rfl,f,by simp [mass]⟩
  refine ⟨δ,⟨by unfold δ; positivity, (div_le_one (by positivity)).mpr (by linarith)⟩,z,?_⟩
  have w := le_csInf (show (deficits A B δ).Nonempty from ⟨0,z⟩) (deficits_nn A B δ)
  have v := deficit_le z
  rw [deficit_eq] at v
  simp [gain,le_antisymm v w]

end Quantum.Height
