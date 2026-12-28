import LeanCourse26.Projects.PeriodicDigits.EventuallyPeriodic

/-!
# Eventually periodic digits give a rational number

Theorem A: if a digit sequence `d : ℕ → Fin b` is eventually periodic, then `Real.ofDigits d` is
rational.

Planned contents:

1. A finite sum of digit terms is rational.
2. If `d (n + p) = d n` for all `n` and `p > 0`, then `ofDigits d * (1 - b⁻ᵖ)` equals the sum of
   the first `p` digit terms.
3. So `ofDigits d` is rational for such `d`.
4. Theorem A: split at the start index `N` and apply 3 to the tail.
-/

namespace PeriodicDigits

theorem rational_sum_ofDigitsTerm {b : ℕ} (d : ℕ → Fin b) (n : ℕ) :
    ∃ q : ℚ, (q : ℝ) = ∑ i ∈ Finset.range n, Real.ofDigitsTerm d i := by
  unfold Real.ofDigitsTerm
  use ∑ i ∈ Finset.range n, (d i : ℚ) * ((b : ℚ) ^ (i + 1))⁻¹
  push_cast
  rfl


-- Definitions and lemmas go here.

end PeriodicDigits
