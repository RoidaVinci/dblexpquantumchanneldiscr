import Quantum.Examples.FlagDetector.FlagLine

noncomputable section
open Set Quantum.Individual Quantum.Control
namespace Quantum.Hidden

variable {E F I J : Type} [Fintype I] [Fintype J]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  (A : Channel I E F) (B : Channel J E F)

theorem nonempty_errors (n : ℕ) : (errors A B n).Nonempty :=
  ⟨_,ℂ,inferInstance,inferInstance,inferInstance,_,_,1,Ideal.stop injectFirst n,norm_one,rfl⟩

theorem clean_nonneg (n : ℕ) : 0 ≤ clean A B n :=
  le_csInf (nonempty_errors A B n) (fun _ h => (bounded A B h).1)

theorem no_calls : clean A B 0 = 1/2 := by
  have e : errors A B 0 = {1/2} := by
    have h : ∀ r ∈ errors A B 0, r = 1/2 := by
      rintro _ ⟨H,_,_,_,p,q,x,T,hx,rfl⟩
      rw [T.zero rfl,hx,one_pow]
    obtain ⟨r,hr⟩ := nonempty_errors A B 0
    ext u
    exact ⟨h u,fun hu => (show r = u from (h r hr).trans (Eq.symm hu)) ▸ hr⟩
  rw [clean,e,csInf_singleton]
end Quantum.Hidden
