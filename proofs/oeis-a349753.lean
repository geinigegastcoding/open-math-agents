import OMAStatements.S_oeis_a349753
import Mathlib

/-! Disproof of Conjecture (1) of OEIS A349753 (every term is coprime to its prime shift).
k = 339176010481 = 7 * 11 * 131 * 3623 * 9281 is odd, its prime shift is
11 * 13 * 137 * 3631 * 9283 = 660345471643 and sigma(k) = 426260330496, so
shift(k) - sigma(k) = (-13) * (shift(k) - 2 k) and k is a term; but 11 divides k and shift(k). -/

open OMA.S_oeis_a349753 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a349753.main) := by
  have np {p q : ℕ} (hq : q.Prime := by norm_num) (hlt : p < q := by norm_num)
      (h : ∀ n, p < n → n < q → ¬ n.Prime := by intro n _ _; interval_cases n <;> norm_num) :
      nextPrime p = q :=
    (Nat.find_eq_iff _).2 ⟨⟨hlt, hq⟩, fun n hn h' => h n h'.1 hn h'.2⟩
  have sm {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) : shift (a * b) = shift a * shift b := by
    simp [shift, Nat.factorization_mul ha hb, Finsupp.prod_add_index', pow_add]
  have sp {p : ℕ} (hp : p.Prime) : shift p = nextPrime p := by simp [shift, hp.factorization]
  have hs : shift 339176010481 = 660345471643 := by
    rw [show 339176010481 = 7 * (11 * (131 * (3623 * 9281))) by norm_num, sm, sm, sm, sm, sp, sp,
      sp, sp, sp, np (p := 7) (q := 11), np (p := 11) (q := 13), np (p := 131) (q := 137),
      np (p := 3623) (q := 3631), np (p := 9281) (q := 9283)] <;> norm_num
  have hσ : sigma 339176010481 = 426260330496 := by
    simp [sigma, ← ArithmeticFunction.sigma_one_apply,
      ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul,
      Nat.primeFactors, ← Nat.primeFactorsList_count_eq, Nat.primeFactorsList_ofNat,
      Finset.sum_range_succ]
  rintro ⟨h, -⟩
  have := h 339176010481 ⟨by norm_num, ⟨169588005240, by norm_num⟩, by rw [hs, hσ]; exact ⟨-13, by norm_num⟩⟩
  rw [hs] at this
  norm_num at this
