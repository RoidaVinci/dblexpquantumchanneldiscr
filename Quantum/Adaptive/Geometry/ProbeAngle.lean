import Quantum.Adaptive.Height.Power
import Quantum.Foundations.Conversion

noncomputable section
open Set Finset
open scoped InnerProductSpace ComplexConjugate
namespace Quantum.Height
variable {E F K : Type} [Fintype K] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

abbrev Ref (K E : Type) := PiLp 2 (fun _ : K => E)
def vec (x : K → E) : Ref K E := WithLp.toLp 2 x

omit [InnerProductSpace ℂ E] in
lemma vec_mass (x : K → E) : ‖vec x‖^2 = mass x := PiLp.norm_sq_eq_of_L2 _ _

lemma vec_diff (x y : K → E) : mass (x-y) = mass x+mass y-2*(⟪vec x,vec y⟫_ℂ).re := by
  rw [← vec_mass,← vec_mass,← vec_mass,show vec (x-y) = vec x - vec y from rfl,@norm_sub_sq ℂ]
  change ‖vec x‖^2 - 2*(⟪vec x,vec y⟫_ℂ).re + ‖vec y‖^2 = _
  ring

def applied (x : K → E) : (E →ₗ[ℂ] F) →ₗ[ℂ] Ref K F where
  toFun a := vec (a ∘ x)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def support (A : Space E F) (x : K → E) := A.map (applied x)

lemma phase_bound {s : ℝ} {u v : E} (hs : 0 ≤ s)
    (h : ∀ c d : ℂ, 2*(⟪c • u,d • v⟫_ℂ).re ≤ s*(‖c • u‖^2+‖d • v‖^2)) :
    ‖⟪u,v⟫_ℂ‖ ≤ s*‖u‖*‖v‖ := by
  by_cases z : ⟪u,v⟫_ℂ = 0
  · rw [z,norm_zero]; positivity
  have p : 0 < ‖⟪u,v⟫_ℂ‖ := norm_pos_iff.mpr z
  have a : 0 < ‖u‖ := norm_pos_iff.mpr fun e => z (by simp [e])
  have b : 0 < ‖v‖ := norm_pos_iff.mpr fun e => z (by simp [e])
  let r := ‖⟪u,v⟫_ℂ‖*‖u‖
  have e := h (⟪u,v⟫_ℂ * (‖v‖:ℂ)) (r:ℂ)
  rw [inner_smul_left,inner_smul_right,map_mul,Complex.conj_ofReal,
      show conj ⟪u,v⟫_ℂ * (‖v‖:ℂ) * (↑r * ⟪u,v⟫_ℂ) =
        (↑r:ℂ) * ↑‖v‖ * (⟪u,v⟫_ℂ * conj ⟪u,v⟫_ℂ) by ring,
      Complex.mul_conj,Complex.normSq_eq_norm_sq,← Complex.ofReal_mul,← Complex.ofReal_mul,
      Complex.ofReal_re,norm_smul,norm_smul,norm_mul,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg b.le,abs_of_nonneg (show 0 ≤ r by unfold r; positivity)] at e
  unfold r at e
  apply le_of_mul_le_mul_left _ (show 0 < 2 * ‖⟪u,v⟫_ℂ‖^2 * ‖u‖ * ‖v‖ by positivity)
  linarith only [e]

theorem support_test {A B : Space E F} {δ : ℝ} (hδ : δ ≤ 1) (x y : K → E) :
    feasible A B δ x y ↔ Angle (1-δ) (support A x) (support B y) := by
  have s := sub_nonneg.mpr hδ
  constructor
  · rintro h _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
    apply phase_bound s
    intro c d
    have e := h _ (A.smul_mem c ha) _ (B.smul_mem d hb)
    rw [vec_diff,← vec_mass,← vec_mass] at e
    change 2 * (⟪vec ((c • a) ∘ x),vec ((d • b) ∘ y)⟫_ℂ).re ≤
      (1-δ)*(‖vec ((c • a) ∘ x)‖^2+‖vec ((d • b) ∘ y)‖^2)
    linarith only [e]
  · intro h a ha b hb
    have e : ‖⟪vec (a ∘ x),vec (b ∘ y)⟫_ℂ‖ ≤ (1-δ)*‖vec (a ∘ x)‖*‖vec (b ∘ y)‖ :=
      h _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
    rw [vec_diff,← vec_mass,← vec_mass]
    linarith only [(Complex.re_le_norm _).trans e,
      mul_nonneg s (sq_nonneg (‖vec (a ∘ x)‖-‖vec (b ∘ y)‖))]

theorem probe_conversion {A B : Space E F} {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1)
    [FiniteDimensional ℂ F] (x y : K → E) :
    feasible A B (1-s) x y ↔ Conversion.Converts (support A x) (support B y) s hs := by
  rw [Conversion.support_conversion,support_test (by linarith [hs.1]),sub_sub_cancel]

end Quantum.Height
