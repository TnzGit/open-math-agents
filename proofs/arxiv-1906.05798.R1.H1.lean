import OMAReductions.R_arxiv_1906_05798_R1
import Mathlib

/-!
# Step `H1` of the reduction `arxiv-1906.05798.R1`.

If `n = 1` then `ω n = 0`, so the bound `max α₁ α₂ ≤ ω n` contradicts `0 < α₁`. If `1 < n`
then `max α₁ α₂ ≤ ω n ≤ 1` forces `α₁ = α₂ = 1`, and the strong-alpha equation becomes
`σ n = n`. But `1` and `n` are both divisors of `n`, so `σ n ≥ n + 1`, a contradiction.
-/

-- Credit: @TnzGit

open scoped BigOperators

theorem OMA.solution : OMA.R_arxiv_1906_05798_R1.H1 := by
  intro n hn hω
  rintro ⟨hn0, a₁, a₂, ha₁, ha₂, hmax, heq⟩
  by_cases hn1 : n = 1
  · rw [hn1, ArithmeticFunction.cardDistinctFactors_one] at hmax
    omega
  · have h1 : a₁ = 1 := by
      have : a₁ ≤ 1 := (Nat.le_max_left a₁ a₂).trans (hmax.trans hω)
      omega
    have h2 : a₂ = 1 := by
      have : a₂ ≤ 1 := (Nat.le_max_right a₁ a₂).trans (hmax.trans hω)
      omega
    rw [h1, h2, one_mul, one_mul] at heq
    have hsg : ArithmeticFunction.sigma 1 n = ∑ d ∈ n.divisors, d :=
      ArithmeticFunction.sigma_one_apply n
    have h1m : (1 : ℕ) ∈ n.divisors := Nat.one_mem_divisors.mpr (Nat.ne_of_gt hn0)
    have hnm : n ∈ n.divisors :=
      (Nat.mem_divisors).2 ⟨Nat.dvd_refl n, Nat.ne_of_gt hn0⟩
    have hlt1 : 1 < n := Nat.lt_of_le_of_ne (Nat.succ_le_of_lt hn0) (Ne.symm hn1)
    have hnm' : n ∈ n.divisors.erase 1 := Finset.mem_erase.mpr ⟨hlt1.ne', hnm⟩
    have hle : n ≤ ∑ d ∈ n.divisors.erase 1, d :=
      Finset.single_le_sum (f := fun d => d) (fun d _ => Nat.zero_le d) hnm'
    have he2 : ∑ d ∈ n.divisors.erase 1, d + 1 = ∑ d ∈ n.divisors, d :=
      Finset.sum_erase_add n.divisors (fun d => d) h1m
    have hlt : n < ArithmeticFunction.sigma 1 n := by
      rw [hsg, ← he2]
      omega
    omega
