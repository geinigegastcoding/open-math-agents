import OMAStatements.S_oeis_a336792
import Mathlib

-- Problem: OEIS A336792, every prime p ≡ 3 (mod 8) gives a solution of x^2 - p y^2 = -2.
-- Upstream: formal-conjectures statements/oeis-a336792.lean:0 (declaration OMA.S_oeis_a336792.main)

/-! Descent on the least `u > 1` with `u² = p v² + 1`. `u` odd: `s(s+1) = p t²` gives a smaller
Pell solution or `a² + 1 = p b²` (impossible mod 8). `u = 2r+2`: `(2r+1)(2r+3) = p v²` gives
`b² = p a² + 2` (impossible mod 8) or the solution `a² - p b² = -2`. -/

namespace A336792Aux

theorem K : ∀ x y : ZMod 8, x ^ 2 + 1 ≠ 3 * y ^ 2 ∧ x ^ 2 ≠ 3 * y ^ 2 + 2 ∧
    (2 * x + 1) ^ 2 ≠ 3 * (2 * y + 1) ^ 2 + 1 := by decide

theorem L {p m n w : ℕ} (hp : p.Prime) (hc : m.Coprime n) (h : m * n = p * w ^ 2) :
    ∃ a b, m = p * a ^ 2 ∧ n = b ^ 2 ∨ m = a ^ 2 ∧ n = p * b ^ 2 := by
  have q {m n : ℕ} (hc : m.Coprime n) (h : m * n = w ^ 2) : (∃ a, m = a ^ 2) ∧ ∃ b, n = b ^ 2 :=
    ⟨exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.2 hc) h,
      exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.2 hc.symm) (by rw [mul_comm, h])⟩
  rcases hp.dvd_mul.1 ⟨_, h⟩ with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · obtain ⟨⟨a, rfl⟩, b, rfl⟩ := q hc.coprime_mul_left (Nat.eq_of_mul_eq_mul_left hp.pos (by linarith))
    exact ⟨a, b, .inl ⟨rfl, rfl⟩⟩
  · obtain ⟨⟨a, rfl⟩, b, rfl⟩ := q hc.coprime_mul_left_right (Nat.eq_of_mul_eq_mul_left hp.pos (by linarith))
    exact ⟨a, b, .inr ⟨rfl, rfl⟩⟩

end A336792Aux

open A336792Aux in
theorem OMA.solution : type_of% @OMA.S_oeis_a336792.main := by
  intro p hp h8
  classical
  have e : (p : ZMod 8) = 3 := by rw [← ZMod.natCast_mod, h8]; rfl
  obtain ⟨a, hx, hy⟩ := Pell.Solution₁.exists_pos_of_not_isSquare (by exact_mod_cast hp.pos)
    (Int.isSquare_natCast_iff.not.2 hp.prime.not_isSquare)
  have h := a.prop
  generalize a.x = x at *
  generalize a.y = y at *
  lift x to ℕ using by omega
  lift y to ℕ using by omega
  have hQ : ∃ u, 1 < u ∧ ∃ v, u ^ 2 = p * v ^ 2 + 1 := ⟨x, by omega, y, by zify; linarith⟩
  obtain ⟨h1, v, hv⟩ := Nat.find_spec hQ
  have hm := fun u => @Nat.find_min _ _ hQ u
  obtain ⟨s, hs | hs⟩ := Nat.even_or_odd' (Nat.find hQ) <;> rw [hs] at h1 hv hm
  · obtain ⟨r, rfl⟩ : ∃ r, s = r + 1 := ⟨s - 1, by omega⟩
    obtain ⟨a, b, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩ :=
      L hp (by simp [show 2 * r + 3 = 2 + (2 * r + 1) by ring, Nat.coprime_add_self_right])
        (by linarith : (2 * r + 1) * (2 * r + 3) = p * v ^ 2)
    · have := congrArg ((↑) : ℕ → ZMod 8) (by linarith : b ^ 2 = p * a ^ 2 + 2)
      push_cast [e] at this
      exact ((K _ _).2.1 this).elim
    · refine ⟨a, b, ?_, by zify at h₁ h₂; linarith⟩
      rcases b with _ | b
      · simp at h₂
      · positivity
  · obtain ⟨t, rfl | rfl⟩ := Nat.even_or_odd' v
    · obtain ⟨a, b, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩ := L hp (by simp) (by linarith : s * (s + 1) = p * t ^ 2)
      · exact (hm b (by linarith [Nat.le_self_pow two_ne_zero b]) ⟨by nlinarith, a, by linarith⟩).elim
      · have := congrArg ((↑) : ℕ → ZMod 8) (by linarith : a ^ 2 + 1 = p * b ^ 2)
        push_cast [e] at this
        exact ((K _ _).1 this).elim
    · have := congrArg ((↑) : ℕ → ZMod 8) hv
      push_cast [e] at this
      exact ((K _ _).2.2 this).elim
