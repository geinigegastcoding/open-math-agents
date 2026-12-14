import OMAReductions.R_oeis_a339185_R1_H1_R1

-- Explicit witnesses for n = 3..8. Each prime index is certified by a Boolean trial-division test
-- pb (valid below 66^2) and a kernel evaluation of Nat.count; the factor count of each sum comes
-- from an explicit factorisation and Nat.primeFactorsList_unique.

open OMA.S_oeis_a339185


private def pb (p : ℕ) : Bool := decide (2 ≤ p ∧ ∀ m ∈ List.range 66, m < 2 ∨ p < m * m ∨ p % m ≠ 0)

private lemma pb_iff {p : ℕ} (hp : p < 4356) : pb p ↔ p.Prime := by
  simp only [pb, decide_eq_true_iff, List.mem_range, Nat.prime_def_le_sqrt]
  refine and_congr_right fun _ => ⟨fun h m hm hs hd => ?_, fun h m _ => ?_⟩
  · have := Nat.le_sqrt.1 hs
    rcases h m (by nlinarith) with _ | _ | h
    · omega
    · omega
    · exact h (Nat.mod_eq_zero_of_dvd hd)
  · by_contra! H
    exact h m H.1 (Nat.le_sqrt.2 H.2.1) (Nat.dvd_of_mod_eq_zero H.2.2)

private lemma ce : ∀ N ≤ 4356, Nat.count Nat.Prime N = Nat.count (pb ·) N
  | 0, _ => rfl
  | k + 1, h => by simp [Nat.count_succ, ce k (by omega), pb_iff (by omega : k < 4356)]

private lemma nthp (p k : ℕ) (hp : p < 4356 := by norm_num) (hb : pb p := by decide +kernel)
    (hc : Nat.count (pb ·) p = k := by decide +kernel) : Nat.nth Nat.Prime k = p := by
  rw [← hc, ← ce p hp.le]
  exact Nat.nth_count ((pb_iff hp).1 hb)

private lemma w {i n : ℕ} (l : List ℕ) (h : consecSum i n = l.prod) (hl : ∀ p ∈ l, p.Prime := by norm_num)
    (e : l.length = n := by rfl) : ∃ i, (consecSum i n).primeFactorsList.length = n :=
  ⟨i, by rw [h, ← (Nat.primeFactorsList_unique rfl hl).length_eq, e]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 1000000 in
theorem OMA.solution : OMA.R_oeis_a339185_R1_H1_R1.H1 := by
  intro n _ _
  interval_cases n
  · exact w (i := 32) [5, 5, 17] (by simp [consecSum, Finset.sum_range_succ, nthp 137 32,
      nthp 139 33, nthp 149 34])
  · exact w (i := 2) [2, 2, 3, 3] (by simp [consecSum, Finset.sum_range_succ, nthp 5 2,
      nthp 7 3, nthp 11 4, nthp 13 5])
  · exact w (i := 12) [3, 3, 3, 3, 3] (by simp [consecSum, Finset.sum_range_succ, nthp 41 12,
      nthp 43 13, nthp 47 14, nthp 53 15, nthp 59 16])
  · exact w (i := 28) [2, 2, 3, 3, 3, 7] (by simp [consecSum, Finset.sum_range_succ, nthp 109 28,
      nthp 113 29, nthp 127 30, nthp 131 31, nthp 137 32, nthp 139 33])
  · exact w (i := 582) [3, 3, 3, 3, 3, 3, 41] (by simp [consecSum, Finset.sum_range_succ,
      nthp 4253 582, nthp 4259 583, nthp 4261 584, nthp 4271 585, nthp 4273 586, nthp 4283 587,
      nthp 4289 588])
  · exact w (i := 103) [2, 2, 2, 2, 2, 3, 7, 7] (by simp [consecSum, Finset.sum_range_succ,
      nthp 569 103, nthp 571 104, nthp 577 105, nthp 587 106, nthp 593 107, nthp 599 108,
      nthp 601 109, nthp 607 110])
