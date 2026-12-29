import Quantum.Foundations.Common

namespace Quantum.Trials

/-- Integer evaluation of the first `k+1` terms after factoring out `b^(n-k)`. -/
def partialWeight (n a b : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => partialWeight n a b k * b +
      (n.descFactorial (k+1) / (k+1).factorial) * a^(k+1)

def numerator (n k a b : ℕ) := partialWeight n a b k * b^(n-k)

end Quantum.Trials
