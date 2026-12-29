# Paper and Lean notation

[Paper](../paper/Quantum_Discrimination_and_Memory.pdf) · [Equation index](Equations.md) · [Types](Statements.md) · [Source](../Challenge.lean)

The names below are in `Quantum.Paper`. All logarithms are natural. The two hypotheses have equal prior probability.

## Channels and memory

| Paper | Lean | Convention |
| --- | --- | --- |
| Eq. (5) | [height_recursion](../Challenge.lean#L26) | The initial subspace is the whole input space. Height is the first index with zero subspace. |
| Theorem 1 | [theorem1](../Challenge.lean#L58) | The two channel actions are distinct. `P` is the infimum of attainable errors. Membership of zero in `errors` means a perfect test exists. |
| Eq. (7) | [theorem1_parallel](../Challenge.lean#L95), [theorem1_sharp](../Challenge.lean#L104) | The parallel model permits joint inputs and arbitrary finite references. The parameter `d` equals height minus one. |
| Eqs. (8)–(10) | [backward_rule](../Challenge.lean#L142), [one_call_power](../Challenge.lean#L117), [error_sandwich](../Challenge.lean#L125) | With one receiver the memory is unrestricted. The comparison bounds twice the mean error by functions of the overlap deficit. |
| Theorem 2 | [cutoff_formula](../Challenge.lean#L155), [theorem2](../Challenge.lean#L162), [theorem2_infinite](../Challenge.lean#L179), [theorem2_exponential](../Challenge.lean#L190) | For m receivers the fixed symmetric channel has index m − 1. Equality at the cutoff belongs to the exponential regime. |
| C.3–C.4 | [qutrit_transition](../Challenge.lean#L212), [capacity_reversal](../Challenge.lean#L266) | One use of the memory between calls, an unrestricted classical record and no other quantum link. Capacity is unassisted and measured in qubits per use. |

The proof of (C10) in [Sharing.lean](../Quantum/Memory/Sharing/Sharing.lean) uses spectral decompositions. The paper uses the inverse estimate (C11). Appendix A.3 derives the divergence interpretation and the algebraic search for the coefficient. [A.5](../paper/Quantum_Discrimination_and_Memory.pdf#page=12) and [A.6](../paper/Quantum_Discrimination_and_Memory.pdf#page=13) contain the proofs of the general feedback law and the characterization of limiting input states.

## Spin detector

| Paper | Lean | Convention |
| --- | --- | --- |
| B.1–B.3 | [balanced_rate](../Challenge.lean#L244), [one_qubit](../Challenge.lean#L235) | The protocol in Eq. (4) guesses on the all-agreement record. The finite-budget optimum uses the angles in B.3. |
| B.4 | [record_penalty](../Challenge.lean#L292), [zero_evidence](../Challenge.lean#L298), [restart_after_loss](../Challenge.lean#L304) | Call k has index k − 1. The sign is withheld before it can be copied or used. The agreement bit remains available. |
| B.5 | [two_call_frontier](../Challenge.lean#L342) | Backup accuracy is (1 + d)/2. In (B9) the coordinates of x are `c,b,a`, and those of y are `u,v,w`. Figure 2 uses r = t = 1/2. |
| B.6 | [announced_loss](../Challenge.lean#L357), [trial_predictions](../Challenge.lean#L366) | The binomial calculation assumes independent trials and the per-trial error bounds in B.6. The acceptance event is at most 880 errors in 14,000 trials. |
| C.1 | [fixed_schedule](../Challenge.lean#L380), [batch_law](../Challenge.lean#L388) | Each list entry is a batch size. The two costs are error with a compulsory answer and abstention with zero mistakes. |
