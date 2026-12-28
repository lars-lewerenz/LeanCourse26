import Mathlib

/-!
# Eventually periodic sequences

Sequences `ℕ → α` with values in an arbitrary type `α`. No real numbers in this file.

Planned contents:

1. The definition of an eventually periodic sequence.
2. A constant sequence is eventually periodic.
3. If `a` is eventually periodic and `f` is any function, then `f ∘ a` is eventually periodic.
4. Dropping the first `k` terms of an eventually periodic sequence gives an eventually periodic
   sequence.
5. If `α` is finite and `a (n + 1) = F (a n)` for some function `F`, then `a` is eventually
   periodic (pigeonhole).
-/

namespace PeriodicDigits

def EventuallyPeriodic {α : Type*} (a : ℕ → α) : Prop :=
  ∃ N p : ℕ, 0 < p ∧ ∀ n : ℕ, a (n + N + p) = a (n + N)

theorem EventuallyPeriodic.const {α : Type*} (c : α) : EventuallyPeriodic (fun _ : ℕ => c) := by
  unfold EventuallyPeriodic
  use 0, 1 -- N = 0, p = 1
  constructor
  · norm_num
  · intro n
    rfl

theorem EventuallyPeriodic.map {α β : Type*} {a : ℕ → α} (ha : EventuallyPeriodic a) (f : α → β) :
    EventuallyPeriodic (f ∘ a) := by
  unfold EventuallyPeriodic at ha ⊢
  obtain ⟨N, p, hp, hn⟩ := ha
  use N, p
  constructor
  · exact hp
  · intro n
    simp [hn]

theorem EventuallyPeriodic.drop {α : Type*} {a : ℕ → α} (ha : EventuallyPeriodic a) (k : ℕ) :
    EventuallyPeriodic (fun n : ℕ => a (n + k)) := by
  unfold EventuallyPeriodic at ha ⊢
  obtain ⟨N, p, hp, hn⟩ := ha
  use N, p
  constructor
  · exact hp
  · intro n
    simpa [Nat.add_left_comm, Nat.add_comm] using hn (n + k)

theorem EventuallyPeriodic.of_repeated_state {α : Type*} {a : ℕ → α} {F : α → α}
    (ha : ∀ n : ℕ, a (n + 1) = F (a n)) (hip : ∃ i p : ℕ, p > 0 ∧ a (i + p) = a i) :
    EventuallyPeriodic a := by
  unfold EventuallyPeriodic
  obtain ⟨i, hi⟩ := hip
  obtain ⟨p, hp⟩ := hi
  obtain ⟨hp0, hap⟩ := hp
  use i, p
  constructor
  · exact hp0
  · intro n
    induction n with
    | zero => simp [hap]
    | succ n ih =>
      have hnp : (n + 1) + i + p = (n + i + p) + 1 := by omega
      have hni : (n + 1) + i = (n + i) + 1 := by omega
      rw [hnp, hni]
      rw [ha, ha]
      rw [ih]

theorem EventuallyPeriodic.of_finite_state {α : Type*} [Finite α] {a : ℕ → α} {F : α → α}
    (h : ∀ n : ℕ, a (n + 1) = F (a n)) :
    EventuallyPeriodic a := by
  apply EventuallyPeriodic.of_repeated_state h
  obtain ⟨i, j, hij, ha⟩ := Finite.exists_ne_map_eq_of_infinite a
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · use i, j - i
    simp
    constructor
    · exact hlt
    · have heq : i + (j - i) = j := by omega
      rw [heq]
      exact ha.symm
  · use j, i - j
    simp
    constructor
    · exact hgt
    · have heq : j + (i - j) = i := by omega
      rw [heq]
      exact ha

end PeriodicDigits
