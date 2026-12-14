import OMAStatements.S_oeis_a243924
import Mathlib

-- Problem: A243924: Irregular triangular array of taxicab norms of Gaussian integers in array G generated as at Comments.
-- Upstream: formal-conjectures statements/oeis-a243924.lean:0 (declaration OMA.S_oeis_a243924.main)

namespace OMA.P_oeis_a243924

open OMA.S_oeis_a243924

def D (z : ℤ × ℤ) : ℤ :=
  if z.2 = 0 then (if 0 ≤ z.1 then z.1 else 2 - z.1)
  else if 0 < z.2 then (if 0 ≤ z.1 then z.1 + z.2 + 1 else z.2 + 2 - z.1)
  else (if 0 ≤ z.1 then z.1 - z.2 + 3 else 3 - z.1 - z.2)

lemma seen_eq (k : ℕ) : seen k = {z | D z ≤ k} := by
  induction k with
  | zero =>
    ext ⟨b, c⟩
    simp only [seen, D, Set.mem_singleton_iff, Prod.mk.injEq, Set.mem_ofPred_eq]
    constructor <;> intro <;> split_ifs at * <;> omega
  | succ k ih =>
    ext ⟨b, c⟩
    simp only [seen, ih, Set.mem_union, Set.mem_image, Set.mem_ofPred_eq, Prod.exists, Prod.mk.injEq]
    constructor
    · rintro ((h | ⟨x, y, h, rfl, rfl⟩) | ⟨x, y, h, rfl, rfl⟩) <;> simp only [D] at * <;>
        split_ifs at * <;> omega
    · intro h
      by_cases h0 : D (b, c) ≤ k
      · exact .inl (.inl h0)
      by_cases h1 : D (b - 1, c) ≤ k
      · exact .inl (.inr ⟨b - 1, c, h1, by ring, rfl⟩)
      refine .inr ⟨c, -b, ?_, neg_neg b, rfl⟩
      simp only [D] at *
      split_ifs at * <;> omega

noncomputable def F (d : ℤ) : Finset (ℤ × ℤ) :=
  {(d, 0)} ∪ {(2 - d, 0)} ∪ (Finset.Icc 1 (d - 1)).image (fun c => (d - 1 - c, c)) ∪
    (Finset.Icc 1 (d - 3)).image (fun c => (c + 2 - d, c)) ∪
    (Finset.Icc 1 (d - 3)).image (fun t => (d - 3 - t, -t)) ∪
    (Finset.Icc 1 (d - 4)).image (fun t => (t + 3 - d, -t))

lemma level_eq (d : ℤ) (hd : 4 ≤ d) : {z : ℤ × ℤ | D z = d} = ↑(F d) := by
  ext ⟨b, c⟩
  simp only [Set.mem_ofPred_eq, F, Finset.coe_union, Finset.coe_singleton, Finset.coe_image,
    Finset.coe_Icc, Set.mem_union, Set.mem_singleton_iff, Set.mem_image, Set.mem_Icc,
    Prod.mk.injEq, D]
  constructor
  · intro h
    split_ifs at h
    · exact .inl (.inl (.inl (.inl (.inl ⟨by omega, by omega⟩))))
    · exact .inl (.inl (.inl (.inl (.inr ⟨by omega, by omega⟩))))
    · exact .inl (.inl (.inl (.inr ⟨c, ⟨by omega, by omega⟩, by omega, rfl⟩)))
    · exact .inl (.inl (.inr ⟨c, ⟨by omega, by omega⟩, by omega, rfl⟩))
    · exact .inl (.inr ⟨-c, ⟨by omega, by omega⟩, by omega, by omega⟩)
    · exact .inr ⟨-c, ⟨by omega, by omega⟩, by omega, by omega⟩
  · rintro (((((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨x, h, rfl, rfl⟩) | ⟨x, h, rfl, rfl⟩) |
      ⟨x, h, rfl, rfl⟩) | ⟨x, h, rfl, rfl⟩) <;> split_ifs <;> omega

lemma F_card (d : ℤ) (hd : 4 ≤ d) : (F d).card = (4 * d - 9).toNat := by
  unfold F
  repeat rw [Finset.card_union_of_disjoint]
  · rw [Finset.card_singleton, Finset.card_singleton]
    repeat rw [Finset.card_image_of_injective _ (by intro x y h; simp only [Prod.mk.injEq] at h; omega)]
    simp only [Int.card_Icc]
    omega
  all_goals
    simp only [Finset.disjoint_left, Finset.mem_union, or_imp, forall_and, Finset.mem_image, Finset.mem_Icc,
      Finset.mem_singleton, Prod.ext_iff, not_exists, not_and, forall_exists_index, and_imp]
    repeat' constructor
  all_goals intros; omega

end OMA.P_oeis_a243924

open OMA.P_oeis_a243924 OMA.S_oeis_a243924 in
theorem OMA.solution : type_of% @OMA.S_oeis_a243924.main := by
  intro n hn
  have hd : (4 : ℤ) ≤ ((n - 1 : ℕ) : ℤ) := by omega
  have : row (n - 1) = {z | D z = (n - 1 : ℕ)} := by
    ext ⟨b, c⟩
    simp only [row, seen_eq, IsLeast, lowerBounds, Set.mem_ofPred_eq]
    have : 0 ≤ D (b, c) := by simp only [D]; split_ifs <;> omega
    exact ⟨fun h => by have := @h.2 (D (b, c)).toNat (by omega); omega,
      fun h => ⟨h.le, fun j _ => by omega⟩⟩
  rw [this, level_eq _ hd, Set.ncard_coe_finset, F_card _ hd]
  omega
