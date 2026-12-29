import Quantum.Spin.Records.TracePenalty
import Quantum.Spin.Batches.Instruments
import Mathlib.MeasureTheory.Function.L2Space

/-! # Integrating the penalty over measured records -/

/-! ## Continuous Bound -/

noncomputable section
open Real Finset Set MeasureTheory Filter
namespace Quantum.Spin
variable {D : Optics} {n : ℕ} {p m e u r : ℝ}

theorem Run.rescale (h : Run D n p m e u) (hr : 0 ≤ r) : Run D n (r*p) (r*m) (r*e) (r*u) := by
  induction h with
  | leaf hp hm low =>
    rw [mul_zero]
    refine .leaf (mul_nonneg hr hp) (mul_nonneg hr hm) ?_
    rw [sqrt_mul hr,sqrt_mul hr,← mul_sub,mul_pow,sq_sqrt hr]
    exact mul_le_mul_of_nonneg_left low hr
  | @step n c b a x y z f g i j hc hb ha hx hy hz _ _ ih jh =>
    simp only [mul_add] at ih jh ⊢
    rw [mul_left_comm r D.r,mul_left_comm r D.r] at ih
    rw [mul_left_comm r D.t,mul_left_comm r D.t] at jh
    exact .step (mul_nonneg hr hc) (mul_nonneg hr hb) (mul_nonneg hr ha)
      (mul_nonneg hr hx) (mul_nonneg hr hy) (mul_nonneg hr hz) ih jh
  | add _ _ ih jh => simp only [mul_add];exact .add ih jh

theorem Cone.rescale (h : Cone p m e) (hr : 0 ≤ r) : Cone (r*p) (r*m) (r*e) := by
  refine ⟨mul_nonneg hr h.hp,mul_nonneg hr h.hm,?_⟩
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left h.sq (sq_nonneg r)).trans_eq (by ring)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {S : Set Ω} {x y c a : Ω → ℝ}

theorem Run.integrate (hx : Integrable x μ) (hy : Integrable y μ) (hc : Integrable c μ)
    (ha : Integrable a μ) (good : ∀ᵐ i ∂μ, i ∈ S) (ne : S.Nonempty)
    (step : ∀ i ∈ S, Run D n (x i) (y i) (c i) (a i)) :
    Run D n (∫ i, x i ∂μ) (∫ i, y i ∂μ) (∫ i, c i ∂μ) (∫ i, a i ∂μ) := by
  classical
  let f (i : Ω) := ((x i,y i),c i,a i)
  have hi : Integrable f μ := (hx.prodMk hy).prodMk (hc.prodMk ha)
  obtain ⟨I,_,w,t,pos,mem,eq⟩ := Quadrature.integral_mem hi good
  let Q (v : (ℝ × ℝ) × ℝ × ℝ) := Run D n v.1.1 v.1.2 v.2.1 v.2.2
  have closure (u : Finset I) : Q (∑ i ∈ u, w i • f (t i)) := by
    induction u using Finset.induction_on with
    | empty =>
      obtain ⟨i,si⟩ := ne
      simpa [Q] using (step i si).rescale (le_refl (0:ℝ))
    | @insert i u h ih =>
      rw [sum_insert h]
      exact Run.add ((step (t i) (mem i)).rescale (pos i)) ih
  have k := closure univ
  rw [eq] at k
  unfold Q at k
  rw [fst_integral hi,snd_integral hi,fst_integral hi.fst,snd_integral hi.fst,
    fst_integral hi.snd,snd_integral hi.snd] at k
  exact k

theorem Cone.integrate (hx : Integrable x μ) (hy : Integrable y μ) (hc : Integrable c μ)
    (ha : Integrable a μ) (good : ∀ᵐ i ∂μ, i ∈ S) (ne : S.Nonempty)
    (step : ∀ i ∈ S, Cone (x i+y i-a i) (a i) (c i)) :
    Cone ((∫ i, x i ∂μ)+(∫ i, y i ∂μ)-(∫ i, a i ∂μ)) (∫ i, a i ∂μ) (∫ i, c i ∂μ) := by
  have hxy : Integrable (fun i => x i+y i) μ := hx.add hy
  rw [← integral_add hx hy,← integral_sub hxy ha]
  exact Batch.integrate Cone (fun l r => l.add r) (fun h hr => h.rescale hr)
    ((hx.add hy).sub ha) ha hc good ne step

end Quantum.Spin

end

/-! ## Measured -/

noncomputable section
open Real Set Finset MeasureTheory
namespace Quantum.Spin.Raw

def attach (v : ℝ) (f : Bool → Bool → ℕ → ℝ) : ℕ → ℝ
  | 0 => v
  | i+1 => ∑ l, ∑ j, f l j i

/-- The last three arguments are summed error, the per-call defect, and
the per-call distance of the subnormalized records. A measured outcome
is available for every subsequent control and every subsequent reading. -/
inductive Measured (D : Optics) (a : Access) : {H : Type} → [NormedAddCommGroup H] →
    [InnerProductSpace ℂ H] → ℕ → H → H → ℝ → (ℕ → ℝ) → (ℕ → ℝ) → Prop
  | read {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [NormedAddCommGroup G] [InnerProductSpace ℂ G] {x y : H} (M : H →ₗᵢ[ℂ] Double G) :
      Measured D a 0 x y (readError M x y) 0 0
  | call {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]
      {n : ℕ} {x y : H} (T : Prep H G) {e : Bool → Bool → ℝ} {u d : Bool → Bool → ℕ → ℝ}
      (child : ∀ l j, Measured D a n (part D T l j x y) (part D T l j y x) (e l j) (u l j) (d l j)) :
      Measured D a (n+1) x y (∑ l, ∑ j, e l j) (attach (T.loss x y) u) (attach (measure a D T x y) d)
  | record {H Ω : Type} {G : Ω → Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [∀ z, NormedAddCommGroup (G z)] [∀ z, InnerProductSpace ℂ (G z)] [MeasurableSpace Ω]
      {n : ℕ} {x y : H} {e : Ω → ℝ} {u d : Ω → ℕ → ℝ} (μ : Measure Ω)
      (T : (z : Ω) → H →ₗ[ℂ] G z) (S : Set Ω) (ne : S.Nonempty) (good : ∀ᵐ z ∂μ, z ∈ S)
      (mass : ∀ v, Integrable (fun z => ‖T z v‖^2) μ) (norm : ∀ v, ∫ z, ‖T z v‖^2 ∂μ = ‖v‖^2)
      (he : Integrable e μ) (hu : ∀ i < n, Integrable (fun z => u z i) μ)
      (hd : ∀ i < n, Integrable (fun z => d z i) μ)
      (child : ∀ z ∈ S, Measured D a n (T z x) (T z y) (e z) (u z) (d z)) :
      Measured D a n x y (∫ z, e z ∂μ) (fun i => ∫ z, u z i ∂μ) (fun i => ∫ z, d z i ∂μ)

variable {D : Optics} {a : Access} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {x y : H} {e : ℝ} {n : ℕ} {u d : ℕ → ℝ}

theorem Measured.gram (h : Measured D a n x y e u d) :
    Run D n (‖x‖^2) (‖y‖^2) e (∑ i ∈ range n, u i) := by
  induction h with
  | read M => rw [sum_range_zero];exact .leaf (sq_nonneg _) (sq_nonneg _) (read_lower M _ _)
  | @call H G _ _ _ _ _ n x y T e u d _ ih =>
    have l := combine (ih true)
    have r := combine (ih false)
    rw [part_a,part_a] at l
    rw [part_b,part_b] at r
    have k := Run.step (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) l r
    rw [T.mass x,T.mass y] at k
    rw [Fintype.sum_bool,sum_range_succ']
    simp only [attach,Prep.loss,Fintype.sum_bool,sum_add_distrib] at k ⊢
    convert k using 1;ring
  | @record H Ω G _ _ _ _ _ n x y e u d μ T S ne good mass norm he hu hd _ ih =>
    have z : ∀ i ∈ range n, Integrable (fun w => u w i) μ := fun i h => hu i (mem_range.mp h)
    rw [← norm x,← norm y,← integral_finsetSum (range n) z]
    exact Run.integrate (mass x) (mass y) he (integrable_finsetSum _ z) good ne ih

theorem Measured.cone (h : Measured D a n x y e u d) {i : ℕ} (hi : i < n) :
    Cone (‖x‖^2+‖y‖^2-u i) (u i) (d i) := by
  induction h generalizing i with
  | read => omega
  | @call H G _ _ _ _ _ n x y T e u d _ ih =>
    cases i with
    | zero => exact measure_cone a D T x y
    | succ i =>
      have k := cone_sum (fun l j => ih l j (Nat.lt_of_succ_lt_succ hi))
      simp only [sum_sub_distrib,conserve] at k;exact k
  | @record H Ω G _ _ _ _ _ n x y e u d μ T S ne good mass norm he hu hd _ ih =>
    rw [← norm x,← norm y]
    exact Cone.integrate (mass x) (mass y) (hd i hi) (hu i hi) good ne (fun z hz => ih z hz hi)

lemma Measured.bound (h : Measured D a n x 0 e u d) (hx : ‖x‖ = 1) :
    Circuit.optimum D n * (1+2*D.t/D.r*(∑ i ∈ range n, u i)) ≤ e/2 := by
  have z := h.gram
  rw [hx,one_pow,norm_zero,zero_pow (by decide : 2 ≠ 0)] at z
  unfold Circuit.optimum;linarith only [z.penalty]

theorem Measured.penalty (h : Measured D a n x 0 e u d) (hx : ‖x‖ = 1) :
    1 + D.t/D.r*(∑ i ∈ range n, (1-√(1-(d i)^2))) ≤ e/2 / Circuit.optimum D n := by
  have z (i : ℕ) (hi : i ∈ range n) : 1-√(1-(d i)^2) ≤ 2*u i := by
    have v := h.cone (mem_range.mp hi)
    exact Circuit.price v.hm (.inl (by simpa [hx] using v.sq))
  have g := sum_le_sum z
  rw [← mul_sum] at g
  have op : 0 < Circuit.optimum D n := half_pos (sheet D n).pos
  rw [le_div_iff₀ op,mul_comm]
  refine le_trans ?_ (h.bound hx)
  apply mul_le_mul_of_nonneg_left _ op.le
  apply add_le_add le_rfl
  exact (mul_le_mul_of_nonneg_left g (div_nonneg D.ht.le D.hr.le)).trans_eq (by ring)

theorem Measured.zero (h : Measured D a n x 0 e u d) (hx : ‖x‖ = 1)
    (he : e/2 = Circuit.optimum D n) {i : ℕ} (hi : i < n) : d i = 0 := by
  have g := h.bound hx
  rw [he] at g
  have hq : 0 < Circuit.optimum D n := half_pos (sheet D n).pos
  have h1 := le_of_mul_le_mul_left (g.trans_eq (mul_one _).symm) hq
  have t := D.ht
  have r := D.hr
  have h2 := nonpos_of_mul_nonpos_right (by linarith only [h1] :
    2*D.t/D.r*(∑ j ∈ range n, u j) ≤ 0) (by positivity : 0 < 2*D.t/D.r)
  have z := le_antisymm ((single_le_sum (f:=u) (fun j hj => (h.cone (mem_range.mp hj)).hm)
    (mem_range.mpr hi)).trans h2) (h.cone hi).hm
  have k := (h.cone hi).sq
  rw [z,mul_zero] at k
  exact sq_eq_zero_iff.mp (le_antisymm k (sq_nonneg _))

end Quantum.Spin.Raw

end

/-! ## Record Space -/

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace Quantum.Spin.RecordSpace

variable {Ω H G : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]

/-- A Kraus density with a common output space, as in the measured tree. -/
structure Density (μ : Measure Ω) (H G : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] where
  A : Ω → H →ₗ[ℂ] G
  measurable : ∀ x, AEStronglyMeasurable (fun z => A z x) μ
  mass : ∀ x, Integrable (fun z => ‖A z x‖^2) μ
  total : ∀ x, ∫ z, ‖A z x‖^2 ∂μ = ‖x‖^2

namespace Density
variable (T : Density μ H G)

lemma mem (x : H) : MemLp (fun z => T.A z x) 2 μ :=
  (memLp_two_iff_integrable_sq_norm (T.measurable x)).mpr (T.mass x)

lemma norm_integral (v : Lp G 2 μ) : ‖v‖^2 = ∫ z, ‖v z‖^2 ∂μ := by
  have h := L2.inner_def (𝕜:=ℂ) v v
  simp_rw [inner_self_eq_norm_sq_to_K] at h
  norm_cast at h

def keep : H →ₗᵢ[ℂ] Lp G 2 μ where
  toFun x := (T.mem x).toLp _
  map_add' x y := by
    rw [← MemLp.toLp_add]
    apply MemLp.toLp_congr
    exact Eventually.of_forall fun z => (T.A z).map_add x y
  map_smul' c x := by
    rw [RingHom.id_apply,← MemLp.toLp_const_smul]
    apply MemLp.toLp_congr
    exact Eventually.of_forall fun z => (T.A z).map_smul c x
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖(T.mem x).toLp _‖^2 = _
    rw [norm_integral,← T.total]
    apply integral_congr_ae
    filter_upwards [(T.mem x).coeFn_toLp] with z hz
    rw [hz]

theorem recover (x : H) : T.keep x =ᵐ[μ] (fun z => T.A z x) := (T.mem x).coeFn_toLp

theorem event (x : H) {S : Set Ω} (hS : MeasurableSet S) :
    (∫ z in S, ‖T.keep x z‖^2 ∂μ) = ∫ z in S, ‖T.A z x‖^2 ∂μ := by
  apply setIntegral_congr_ae hS
  filter_upwards [T.recover x] with z hz
  intro _
  rw [hz]

theorem overlap (x y : H) : (∫ z, ⟪T.A z x,T.A z y⟫_ℂ ∂μ) = ⟪x,y⟫_ℂ := by
  rw [← T.keep.inner_map_map x y,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [T.recover x,T.recover y] with z hx hy
  rw [hx,hy]

end Density
end Quantum.Spin.RecordSpace

end
