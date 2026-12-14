import OMAStatements.S_oeis_a348514
import Mathlib

/-! Disproof of the squarefreeness conjecture in OEIS A348514.
k = 33045325117325 = 5^2 * 541 * 599 * 877 * 4651 > 4 has prime shift
7^2 * 547 * 601 * 881 * 4657 = 2 * k + 1, but 5^2 divides k. The prime shift is completely
multiplicative, which reduces the computation to the five prime powers. -/

open OMA.S_oeis_a348514 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a348514.main) := by
  have np {p q : ℕ} (hq : q.Prime := by norm_num) (hlt : p < q := by norm_num)
      (h : ∀ n, p < n → n < q → ¬ n.Prime := by intro n _ _; interval_cases n <;> norm_num) :
      nextPrime p = q :=
    (Nat.find_eq_iff _).2 ⟨⟨hlt, hq⟩, fun n hn h' => h n h'.1 hn h'.2⟩
  have e (n : ℕ) : primeShift n = n.factorization.prod fun p e => nextPrime p ^ e := by
    rw [primeShift, Finsupp.prod, Nat.support_factorization]
  have sm {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
      primeShift (a * b) = primeShift a * primeShift b := by
    simp [e, Nat.factorization_mul ha hb, Finsupp.prod_add_index', pow_add]
  have sp {p k : ℕ} (hp : p.Prime) : primeShift (p ^ k) = nextPrime p ^ k := by
    simp [e, hp.factorization_pow]
  intro h
  have := h 33045325117325 (by
    rw [show 33045325117325 = 5 ^ 2 * (541 ^ 1 * (599 ^ 1 * (877 ^ 1 * 4651 ^ 1))) by norm_num,
      sm, sm, sm, sm, sp, sp, sp, sp, sp, np (p := 5) (q := 7), np (p := 541) (q := 547),
      np (p := 599) (q := 601), np (p := 877) (q := 881), np (p := 4651) (q := 4657)] <;>
      norm_num) (by norm_num) 5 ⟨1321813004693, by norm_num⟩
  norm_num at this
