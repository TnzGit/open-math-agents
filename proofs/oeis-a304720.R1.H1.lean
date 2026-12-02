import OMAReductions.R_oeis_a304720_R1
import Mathlib

/-!
# Step `H1` of the reduction `oeis-a304720.R1`

The sequence is the squarefree indicator: every `n > 1` is the difference of two terms of the
form `(n − (4^k − k)) + (4^k − k)` with `4^k − k < n` and squarefree difference, for a bounded
choice of `k`. The case `n ≤ 300` is closed by `interval_cases` with explicit witnesses;
squarefreeness goes via `Nat.squarefree_iff_prime_squarefree` and case enumeration below
`Nat.sqrt`. The `n > 300` part is left to `H2`.
-/

-- Credit: @TnzGit

set_option maxHeartbeats 400000000 in
theorem OMA.solution : OMA.R_oeis_a304720_R1.H1 := by
  intro n hn
  interval_cases n
  · exact fun hn => absurd hn (by omega)
  · exact fun hn => absurd hn (by omega)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 1 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 1 = 1 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 2 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 2 = 1 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 3 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 3 = 1 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨1, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 2 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 2 = 1 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 5 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 5 = 2 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 6 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 6 = 2 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 7 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 7 = 2 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨1, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 6 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 6 = 2 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨1, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 7 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 7 = 2 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 10 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 10 = 3 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 11 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 11 = 3 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨1, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 10 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 10 = 3 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 13 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 13 = 3 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 14 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 14 = 3 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 15 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 15 = 3 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨1, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 14 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 14 = 3 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 17 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 17 = 4 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨2, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 5 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 5 = 2 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 19 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 19 = 4 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨2, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 7 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 7 = 2 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 21 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 21 = 4 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 22 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 22 = 4 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 23 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 23 = 4 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨1, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 22 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 22 = 4 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨1, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 23 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 23 = 4 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 26 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 26 = 5 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨2, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 14 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 14 = 3 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨1, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 26 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 26 = 5 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 29 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 29 = 5 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 30 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 30 = 5 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 31 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 31 = 5 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨1, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 30 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 30 = 5 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 33 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 33 = 5 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 34 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 34 = 5 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 35 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 35 = 5 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨1, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 34 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 34 = 5 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 37 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 37 = 6 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 38 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 38 = 6 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 39 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 39 = 6 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨1, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 38 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 38 = 6 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 41 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 41 = 6 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 42 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 42 = 6 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 43 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 43 = 6 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨1, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 42 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 42 = 6 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨1, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 43 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 43 = 6 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 46 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 46 = 6 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 47 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 47 = 6 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨1, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 46 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 46 = 6 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨1, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 47 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 47 = 6 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨2, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 37 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 37 = 6 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 51 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 51 = 7 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨2, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 39 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 39 = 6 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 53 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 53 = 7 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨2, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 41 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 41 = 6 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 55 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 55 = 7 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨2, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 43 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 43 = 6 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 57 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 57 = 7 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 58 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 58 = 7 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 59 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 59 = 7 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨1, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 58 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 58 = 7 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 61 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 61 = 7 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 62 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 62 = 7 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨1, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 61 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 61 = 7 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨1, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 62 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 62 = 7 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 65 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 65 = 8 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 66 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 66 = 8 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 67 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 67 = 8 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨1, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 66 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 66 = 8 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 69 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 69 = 8 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 70 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 70 = 8 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 71 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 71 = 8 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨1, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 70 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 70 = 8 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 73 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 73 = 8 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 74 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 74 = 8 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨1, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 73 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 73 = 8 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨1, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 74 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 74 = 8 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 77 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 77 = 8 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 78 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 78 = 8 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 79 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 79 = 8 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨1, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 78 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 78 = 8 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨1, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 79 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 79 = 8 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 82 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 82 = 9 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 83 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 83 = 9 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨1, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 82 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 82 = 9 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 85 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 85 = 9 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 86 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 86 = 9 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 87 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 87 = 9 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨1, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 86 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 86 = 9 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 89 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 89 = 9 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨2, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 77 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 77 = 8 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 91 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 91 = 9 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨2, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 79 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 79 = 8 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 93 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 93 = 9 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 94 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 94 = 9 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 95 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 95 = 9 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨1, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 94 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 94 = 9 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 97 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 97 = 9 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨2, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 85 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 85 = 9 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨1, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 97 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 97 = 9 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨2, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 87 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 87 = 9 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 101 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 101 = 10 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 102 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 102 = 10 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 103 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 103 = 10 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨1, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 102 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 102 = 10 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 105 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 105 = 10 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 106 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 106 = 10 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 107 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 107 = 10 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨1, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 106 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 106 = 10 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 109 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 109 = 10 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 110 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 110 = 10 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 111 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 111 = 10 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨1, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 110 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 110 = 10 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 113 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 113 = 10 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 114 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 114 = 10 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 115 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 115 = 10 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨1, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 114 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 114 = 10 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨1, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 115 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 115 = 10 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 118 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 118 = 10 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 119 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 119 = 10 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨1, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 118 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 118 = 10 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨1, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 119 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 119 = 10 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 122 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 122 = 11 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 123 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 123 = 11 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨1, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 122 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 122 = 11 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨1, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 123 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 123 = 11 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨2, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 113 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 113 = 10 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 127 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 127 = 11 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨2, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 115 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 115 = 10 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 129 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 129 = 11 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 130 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 130 = 11 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 131 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 131 = 11 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨1, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 130 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 130 = 11 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 133 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 133 = 11 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 134 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 134 = 11 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨1, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 133 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 133 = 11 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨1, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 134 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 134 = 11 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 137 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 137 = 11 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 138 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 138 = 11 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 139 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 139 = 11 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨1, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 138 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 138 = 11 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 141 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 141 = 11 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 142 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 142 = 11 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 143 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 143 = 11 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨1, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 142 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 142 = 11 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 145 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 145 = 12 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 146 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 146 = 12 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨1, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 145 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 145 = 12 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨1, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 146 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 146 = 12 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 149 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 149 = 12 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨2, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 137 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 137 = 11 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 151 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 151 = 12 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨2, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 139 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 139 = 11 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨1, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 151 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 151 = 12 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 154 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 154 = 12 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 155 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 155 = 12 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨1, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 154 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 154 = 12 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 157 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 157 = 12 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 158 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 158 = 12 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 159 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 159 = 12 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨1, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 158 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 158 = 12 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 161 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 161 = 12 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨2, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 149 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 149 = 12 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 163 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 163 = 12 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨2, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 151 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 151 = 12 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 165 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 165 = 12 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 166 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 166 = 12 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 167 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 167 = 12 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨1, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 166 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 166 = 12 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨1, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 167 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 167 = 12 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 170 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 170 = 13 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨2, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 158 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 158 = 12 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨1, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 170 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 170 = 13 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 173 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 173 = 13 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 174 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 174 = 13 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨1, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 173 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 173 = 13 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨1, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 174 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 174 = 13 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 177 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 177 = 13 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 178 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 178 = 13 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 179 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 179 = 13 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨1, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 178 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 178 = 13 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 181 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 181 = 13 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 182 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 182 = 13 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 183 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 183 = 13 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨1, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 182 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 182 = 13 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 185 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 185 = 13 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 186 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 186 = 13 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 187 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 187 = 13 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨1, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 186 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 186 = 13 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨1, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 187 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 187 = 13 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 190 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 190 = 13 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 191 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 191 = 13 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨1, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 190 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 190 = 13 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 193 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 193 = 13 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 194 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 194 = 13 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 195 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 195 = 13 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨1, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 194 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 194 = 13 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 197 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 197 = 14 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨2, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 185 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 185 = 13 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 199 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 199 = 14 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨2, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 187 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 187 = 13 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 201 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 201 = 14 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 202 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 202 = 14 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 203 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 203 = 14 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨1, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 202 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 202 = 14 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 205 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 205 = 14 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 206 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 206 = 14 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨1, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 205 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 205 = 14 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨1, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 206 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 206 = 14 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 209 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 209 = 14 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 210 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 210 = 14 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 211 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 211 = 14 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨1, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 210 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 210 = 14 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 213 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 213 = 14 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 214 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 214 = 14 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 215 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 215 = 14 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨1, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 214 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 214 = 14 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 217 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 217 = 14 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 218 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 218 = 14 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 219 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 219 = 14 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨1, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 218 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 218 = 14 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 221 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 221 = 14 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 222 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 222 = 14 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 223 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 223 = 14 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨1, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 222 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 222 = 14 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨1, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 223 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 223 = 14 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 226 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 226 = 15 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 227 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 227 = 15 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨1, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 226 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 226 = 15 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 229 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 229 = 15 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 230 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 230 = 15 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 231 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 231 = 15 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨1, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 230 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 230 = 15 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 233 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 233 = 15 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨2, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 221 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 221 = 14 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 235 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 235 = 15 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨2, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 223 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 223 = 14 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 237 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 237 = 15 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 238 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 238 = 15 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 239 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 239 = 15 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨1, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 238 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 238 = 15 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 241 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 241 = 15 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨2, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 229 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 229 = 15 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨1, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 241 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 241 = 15 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨2, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 231 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 231 = 15 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨3, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 185 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 185 = 13 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 246 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 246 = 15 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 247 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 247 = 15 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨1, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 246 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 246 = 15 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 249 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 249 = 15 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨2, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 237 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 237 = 15 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 251 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 251 = 15 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨2, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 239 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 239 = 15 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 253 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 253 = 15 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 254 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 254 = 15 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 255 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 255 = 15 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨1, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 254 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 254 = 15 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 257 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 257 = 16 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 258 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 258 = 16 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 259 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 259 = 16 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨1, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 258 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 258 = 16 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨1, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 259 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 259 = 16 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 262 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 262 = 16 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 263 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 263 = 16 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨1, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 262 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 262 = 16 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 265 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 265 = 16 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 266 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 266 = 16 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 267 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 267 = 16 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨1, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 266 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 266 = 16 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 269 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 269 = 16 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨2, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 257 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 257 = 16 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 271 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 271 = 16 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨2, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 259 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 259 = 16 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 273 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 273 = 16 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 274 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 274 = 16 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨1, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 273 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 273 = 16 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨1, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 274 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 274 = 16 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 277 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 277 = 16 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 278 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 278 = 16 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨1, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 277 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 277 = 16 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨1, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 278 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 278 = 16 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 281 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 281 = 16 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 282 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 282 = 16 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 283 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 283 = 16 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨1, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 282 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 282 = 16 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 285 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 285 = 16 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 286 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 286 = 16 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 287 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 287 = 16 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨1, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 286 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 286 = 16 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨1, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 287 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 287 = 16 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 290 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 290 = 17 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 291 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 291 = 17 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨1, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 290 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 290 = 17 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 293 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 293 = 17 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨2, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 281 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 281 = 16 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 295 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 295 = 17 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨2, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 283 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 283 = 16 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨1, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 295 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 295 = 17 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 298 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 298 = 17 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
  · refine fun _ => ⟨0, by omega, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have h1 : q ≤ Nat.sqrt 299 := by
      rw [Nat.le_sqrt]
      exact Nat.le_of_dvd (by norm_num) hqq
    have hsq : Nat.sqrt 299 = 17 := by norm_num
    rw [hsq] at h1
    interval_cases q
    all_goals exact absurd (And.intro hq hqq) (by decide)
