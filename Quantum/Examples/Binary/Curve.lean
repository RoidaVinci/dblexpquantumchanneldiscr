import Quantum.Foundations.Common

noncomputable section
open Set Real Filter Topology
namespace Quantum.Memory

lemma power_mem {y : ℝ} (h : y ∈ Ico (0:ℝ) 1) (k : ℕ) : y^(k+1) ∈ Ico (0:ℝ) 1 :=
  ⟨pow_nonneg h.1 _, pow_lt_one₀ h.1 h.2 (by omega)⟩

end Quantum.Memory
