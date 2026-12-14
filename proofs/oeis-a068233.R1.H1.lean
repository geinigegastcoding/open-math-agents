import OMAReductions.R_oeis_a068233_R1

-- The consecutive primes 180799, 180811, 180847, 180871, 180883, 180907 are all 7 mod 12.

private lemma T {p : ℕ} (n : ℕ) (hp : p.Prime) (h : ∀ k < n, ¬ (p + 1 + k).Prime) :
    Nat.count Nat.Prime (p + 1 + n) = Nat.count Nat.Prime p + 1 := by
  rw [Nat.count_add, Nat.count_of_forall_not h, add_zero, Nat.count_succ, if_pos hp]

theorem OMA.solution : OMA.R_oeis_a068233_R1.H1 := by
  have a := T (p := 180799) 11 (by norm_num) fun k _ => by interval_cases k <;> norm_num
  have b := T (p := 180811) 35 (by norm_num) fun k _ => by interval_cases k <;> norm_num
  have c := T (p := 180847) 23 (by norm_num) fun k _ => by interval_cases k <;> norm_num
  have d := T (p := 180871) 11 (by norm_num) fun k _ => by interval_cases k <;> norm_num
  have e := T (p := 180883) 23 (by norm_num) fun k _ => by interval_cases k <;> norm_num
  norm_num at a b c d e
  intro n _ hn
  refine ⟨Nat.count Nat.Prime 180799, fun j hj => ?_⟩
  obtain ⟨q, hq, hc, h7⟩ : ∃ q, q.Prime ∧ Nat.count Nat.Prime q = Nat.count Nat.Prime 180799 + j ∧
      q % 12 = 7 := by
    have : j < 6 := by omega
    interval_cases j
    exacts [⟨180799, by norm_num, by omega, rfl⟩, ⟨180811, by norm_num, by omega, rfl⟩,
      ⟨180847, by norm_num, by omega, rfl⟩, ⟨180871, by norm_num, by omega, rfl⟩,
      ⟨180883, by norm_num, by omega, rfl⟩, ⟨180907, by norm_num, by omega, rfl⟩]
  rw [← hc, Nat.nth_count hq, h7]
