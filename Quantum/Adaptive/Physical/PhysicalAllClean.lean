import Quantum.Adaptive.Physical.PhysicalAll
import Quantum.Noise.Replacement.HiddenNoise

noncomputable section
open Finset Quantum.Height Quantum.Sharing Quantum.Capacity
open Quantum.Individual (Channel miss₀ miss₁)
namespace Quantum.Physical

variable {E F H I J : Type} [Fintype I] [Fintype J]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  {A : Channel I E F} {B : Channel J E F} {n m : ℕ} {ph : Bool} {p q : H → ℝ}

theorem Tree.ideal (T : Tree A B m H n ph p q) : Hidden.Ideal A B H n p q := by
  induction T with
  | stop T => exact .stop T _
  | memory M _ _ _ _ ih => exact .record M (fun _ => ih)
  | record M a b _ ih => exact .record M ih
  | device _ ih => exact .use ih

theorem risks_ideal (A : Channel I E F) (B : Channel J E F) (m n : ℕ) :
    risks A B m n ⊆ Hidden.errors A B n := by
  rintro z ⟨G,_,_,_,f,g,x,T,h,w⟩
  exact ⟨G,inferInstance,inferInstance,inferInstance,f,g,x,T.ideal,h,w⟩

theorem shareable_one {L R : Type} [Fintype R] {K : Kernel L R} (h : channel K) :
    Shareable 1 K := by
  obtain ⟨S,_,W,e⟩ := h.1
  let V : L → R × Unit → S → ℂ := fun i r => W i r.1
  have f : first (kraus V) = K := by
    rw [e]
    funext i j x y
    simp [first,V,kraus]
  exact ⟨kraus V,channel_of_first ⟨S,inferInstance,V,rfl⟩ (f.symm ▸ h),f,trivial⟩

def keep (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] : Channel Unit H H :=
  ⟨fun _ => LinearMap.id,by simp⟩

omit [FiniteDimensional ℂ H] in
lemma keep_one {L : Type} [Fintype L] (X : OrthonormalBasis L ℂ H) :
    Shareable 1 (matrix (keep H) X X) := by
  classical
  have q : matrix (keep H) X X = Capacity.identity L := by
    unfold matrix Capacity.identity
    apply congrArg kraus
    funext i j k
    simp [entries,keep,coords,eq_comm]
  rw [q]
  exact shareable_one (identity_channel L)

lemma Tree.pass (T : Tree A B 1 H n false p q) : Tree A B 1 H n true p q := by
  have t := Tree.memory (keep H) _ _ (keep_one (stdOrthonormalBasis ℂ H)) T
  have eq (f : H → ℝ) : (keep H).apply f = f := by
    funext x; simp [Individual.Channel.apply,keep]
  rwa [eq,eq] at t

variable [Nontrivial E]

/-- Spend all remaining calls after committing to one of the two decisions. -/
lemma commit (A : Channel I E F) (B : Channel J E F) (n : ℕ) {a b : ℝ}
    (h : a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 0) :
    Tree A B 1 H n false (fun x => a*‖x‖^2) (fun x => b*‖x‖^2) := by
  induction n generalizing H with
  | zero =>
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · simpa [injectFirst,both] using
        (Tree.stop (A:=A) (B:=B) (m:=1) (H:=H) injectFirst false)
    · simpa [Qubit.injectSecond,both] using
        (Tree.stop (A:=A) (B:=B) (m:=1) (H:=H) Qubit.injectSecond false)
  | succ n ih =>
    obtain ⟨u,_,hu,_,_,_⟩ := tagged_zero (space A) (space B)
    have hx : ‖vec u‖ = 1 := Qubit.sq_unit (by rw [vec_mass,hu])
    have t := Tree.device (K:=Bool) (ih (H:=Ref Bool F)).pass
    have eq {S : Type} [Fintype S] (M : Channel S E F) (c : ℝ) :
        after (K:=Bool) M (fun z => c*‖z‖^2) = (fun x => c*‖x‖^2) := by
      funext x
      rw [after,← mul_sum,amplify_total]
    rw [eq,eq] at t
    have w := t.prepend (reset hx)
    have k (c : ℝ) : (reset hx).apply (fun z => c*‖z‖^2) = (fun x => c*‖x‖^2) := by
      funext x; simp [Individual.Channel.apply,reset,norm_smul,hx]
    rw [k,k] at w
    let R := stdOrthonormalBasis ℂ H
    have z := Tree.record ⟨General.readout R,General.readout_total R⟩
      (fun _ x => a*‖x‖^2) (fun _ x => b*‖x‖^2) (fun _ => w)
    simpa only [← mul_sum,General.readout_total] using z

lemma padded_stop (A : Channel I E F) (B : Channel J E F) (n : ℕ) (T : H →ₗᵢ[ℂ] Double H) :
    Tree A B 1 H n false (miss₀ T) (miss₁ T) := by
  let M : Channel Bool H H :=
    ⟨fun i => if i then leftMap T else rightMap T,fun x => by
      rw [Fintype.sum_bool];exact Qubit.mass T x⟩
  have z := Tree.record M (fun i x => (if i then 0 else 1)*‖x‖^2)
    (fun i x => (if i then 1 else 0)*‖x‖^2)
    (fun i => commit A B n (by cases i <;> simp))
  change Tree A B 1 H n false (fun x => ‖(T x).snd‖^2) (fun x => ‖(T x).fst‖^2)
  simpa [M,leftMap,rightMap] using z

theorem of_ideal (T : Hidden.Ideal A B H n p q) : Tree A B 1 H n false p q := by
  induction T with
  | stop T n => exact padded_stop A B n T
  | record T _ ih => exact .record T _ _ ih
  | use _ ih => exact .device ih.pass

theorem risks_one (A : Channel I E F) (B : Channel J E F) (n : ℕ) :
    risks A B 1 n = Hidden.errors A B n := by
  refine Set.Subset.antisymm (risks_ideal A B 1 n) ?_
  rintro z ⟨G,_,_,_,f,g,x,T,h,w⟩
  exact ⟨G,inferInstance,inferInstance,inferInstance,f,g,x,of_ideal T,h,w⟩

theorem optimum_one (A : Channel I E F) (B : Channel J E F) (n : ℕ) :
    optimum A B 1 n = Hidden.clean A B n := by rw [optimum,risks_one,Hidden.clean]

end Quantum.Physical
