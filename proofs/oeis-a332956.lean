import OMAStatements.S_oeis_a332956
import Mathlib

/-! Disproof of conjecture 2: none of 129589, ..., 129608 is a symmetrical Zumkeller number.
A Zumkeller number n has an even divisor sum at least 2 n; every number of the window is
deficient except 129600 (odd divisor sum) and 129594, 129606, whose non-divisors below n
have an odd sum (n (n - 1) / 2 is odd and the proper divisors have an even sum). -/

open OMA.S_oeis_a332956 Finset in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a332956.main) := by
  rintro ⟨-, h, -⟩
  obtain ⟨s, h1, h2, ⟨h0, A, hA, e⟩, B, hB, f⟩ := h 129589
  have a := sum_sdiff (f := fun k => k) hA
  have b := sum_sdiff (f := fun k => k) hB
  have c : ∑ k ∈ s.properDivisors, k + ∑ k ∈ nonDivisors s, k = ∑ k ∈ Ico 1 s, k :=
    sum_filter_add_sum_filter_not _ _ _
  have d := sum_range_id_mul_two s
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot h0] at d
  simp only [zero_add] at d
  have g := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := s)
  have : s ≤ ∑ k ∈ A, k ∨ s ≤ ∑ k ∈ s.divisors \ A, k := by
    by_cases hs : s ∈ A
    · exact .inl (single_le_sum (f := fun k => k) (by simp) hs)
    · exact .inr (single_le_sum (f := fun k => k) (by simp)
        (mem_sdiff.2 ⟨Nat.mem_divisors_self s h0.ne', hs⟩))
  have hs := ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k := 1) h0.ne'
  rw [ArithmeticFunction.sigma_one_apply] at hs
  interval_cases s <;>
    simp [Nat.primeFactors, ← Nat.primeFactorsList_count_eq, Nat.primeFactorsList_ofNat, sum_range_succ] at hs <;>
    omega
