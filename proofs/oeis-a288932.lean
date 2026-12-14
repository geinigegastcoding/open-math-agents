import OMAStatements.S_oeis_a288932

-- Problem: A288932: Fixed point of the mapping 00->1000, 10->10101, starting with 00.
-- Upstream: formal-conjectures statements/oeis-a288932.lean:0 (declaration OMA.S_oeis_a288932.main)

namespace P1A288932

open OMA.S_oeis_a288932

def F : List Bool → List Bool
  | [] => [false, false]
  | true :: bs => true :: false :: F bs
  | false :: bs => true :: F bs

def M : List Bool → List Bool
  | [] => [true]
  | true :: bs => true :: true :: false :: M bs
  | false :: bs => false :: M bs

theorem key (cs : List Bool) : step (F (M cs)) = F (M (M cs)) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨z, h⟩ : ∃ z, F (M cs) = true :: z := by
      rcases cs with _ | ⟨_ | _, _⟩ <;> exact ⟨_, rfl⟩
    cases c
    · show step (true :: F (M cs)) = true :: F (M (M cs))
      rw [← ih, h]; rfl
    · show step (true :: false :: true :: false :: true :: F (M cs)) = true :: false :: true ::
        false :: true :: true :: false :: true :: false :: true :: true :: F (M (M cs))
      rw [← ih, h]; rfl

theorem cM (bs : List Bool) :
    (M bs).count true = 2 * bs.count true + 1 ∧ (M bs).count false = bs.count false + bs.count true := by
  induction bs with
  | nil => simp [M]
  | cons b bs ih => cases b <;> simp only [M, List.count_cons, ih.1, ih.2, Bool.true_beq, Bool.false_beq, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] <;> omega

theorem lF (bs : List Bool) : (F bs).length = 2 + 2 * bs.count true + bs.count false := by
  induction bs with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [F, ih] <;> omega

theorem cnt (k : ℕ) :
    (M^[k] []).count true + 1 = 2 ^ k ∧ (M^[k] []).count false + k + 1 = 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', (cM _).1, (cM _).2, pow_succ]; omega

theorem itF (k : ℕ) : step^[k] [false, false] = F (M^[k] []) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    rcases k with _ | k
    · rfl
    · simp only [Function.iterate_succ_apply', key]

end P1A288932

open OMA.S_oeis_a288932 P1A288932 in
theorem OMA.solution : type_of% @OMA.S_oeis_a288932.main := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨h1, h2⟩ := cnt k
  zify at h1 h2
  simp only [iter, A123720, Nat.add_sub_cancel, itF, lF]
  push_cast
  linear_combination 2 * h1 + h2
