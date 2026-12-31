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

theorem ofDigits_mul_one_sub_inv_pow {b : ℕ} {d : ℕ → Fin b} {p : ℕ} (h : ∀n : ℕ, d (n + p) = d n) :
    Real.ofDigits d * (1 - ((b : ℝ) ^ p)⁻¹) = ∑ i ∈ Finset.range p, Real.ofDigitsTerm d i := by
  have hsplit := Real.ofDigits_eq_sum_add_ofDigits d p
  have funex : (fun x ↦ d (x + p)) = d := by
    funext x
    rw [h]
  rw [funex] at hsplit
  linear_combination hsplit

theorem rational_ofDigits_of_periodic {b : ℕ} (hb : b > 1) {d : ℕ → Fin b} {p : ℕ} (hp : p > 0)
    (h : ∀ n : ℕ, d (n + p) = d n) : ∃ q : ℚ, (q : ℝ) = Real.ofDigits d := by
  obtain ⟨s, hs⟩ := rational_sum_ofDigitsTerm d p
  have hperiod := ofDigits_mul_one_sub_inv_pow h
  rw [← hs] at hperiod
  use s / (1 - ((b : ℚ)^p)⁻¹)
  push_cast
  rw [← hperiod]
  have hbppos : 1 < (b : ℝ)^p := by
    apply one_lt_pow₀
    · exact_mod_cast hb
    · omega
  have hbinvone : ((b : ℝ)^p)⁻¹ < 1 := by
    apply inv_lt_one_of_one_lt₀
    exact hbppos
  have honebpinvpos : 0 < 1 - ((b : ℝ)^p)⁻¹ := by
    apply sub_pos.mpr
    exact hbinvone
  apply mul_div_cancel_right₀
  apply ne_of_gt
  exact honebpinvpos

theorem rational_ofDigits_of_eventuallyPeriodic {b : ℕ} (hb : b > 1) {d : ℕ → Fin b}
    (hd: EventuallyPeriodic d) : ∃ q : ℚ, (q : ℝ) = Real.ofDigits d := by
  obtain ⟨N, p, hp, hperiod⟩ := hd
  let e : ℕ → Fin b := fun n ↦ d (n + N)
  have he : ∀ n : ℕ, e (n + p) = e n := by
    intro n
    calc e (n + p) = d (n + p + N) := by rfl
      _ = d (n + N + p) := by rw [Nat.add_right_comm]
      _ = d (n + N) := by apply hperiod
      _ = e n := by rfl
  obtain ⟨s, hs⟩ := rational_sum_ofDigitsTerm d N
  obtain ⟨t, ht⟩ := rational_ofDigits_of_periodic hb hp he
  use s + ((b : ℚ)^N)⁻¹ * t
  push_cast
  rw [hs, ht]
  apply (Real.ofDigits_eq_sum_add_ofDigits d N).symm



end PeriodicDigits
