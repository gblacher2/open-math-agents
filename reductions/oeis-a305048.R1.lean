import OMAStatements.S_oeis_a305048

-- Reduction oeis-a305048.R1 of A305048: Number of ordered pairs (k, m) of nonnegative integers such that 5^k + 10^m is not only a primitive root modulo prime(n) but also 
-- Credit: @gblacher2
-- H1: the finite range 7 < p ≤ 1000.
-- H2: the strengthened open tail p > 1000 where none of 2, 6, 11, 15, 26
-- (5^0+10^0, 5^1+10^0, 5^0+10^1, 5^1+10^1, 5^2+10^0) is a primitive root modulo p;
-- the other primes p > 1000 are settled directly in `main`.

namespace OMA.R_oeis_a305048_R1

open OMA.S_oeis_a305048

/-- The finite range p ≤ 1000. -/
def H1 : Prop :=
  ∀ p : ℕ, p ≤ 1000 → Nat.Prime p → 7 < p →
    ∃ k m : ℕ, 5 ^ k + 10 ^ m < p ∧ IsPrimitiveRootMod (5 ^ k + 10 ^ m) p

/-- The strengthened open tail: primes p > 1000 for which none of the five smallest values
5^k + 10^m is a primitive root. -/
def H2 : Prop :=
  ∀ p : ℕ, 1000 < p → Nat.Prime p →
    ¬ IsPrimitiveRootMod (5 ^ 0 + 10 ^ 0) p →
    ¬ IsPrimitiveRootMod (5 ^ 1 + 10 ^ 0) p →
    ¬ IsPrimitiveRootMod (5 ^ 0 + 10 ^ 1) p →
    ¬ IsPrimitiveRootMod (5 ^ 1 + 10 ^ 1) p →
    ¬ IsPrimitiveRootMod (5 ^ 2 + 10 ^ 0) p →
    ∃ k m : ℕ, 5 ^ k + 10 ^ m < p ∧ IsPrimitiveRootMod (5 ^ k + 10 ^ m) p

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a305048.main := by
  intro h1 h2 p hp h7
  rcases Nat.lt_or_ge 1000 p with hgt | hle
  · by_cases r1 : IsPrimitiveRootMod (5 ^ 0 + 10 ^ 0) p
    · exact ⟨0, 0, by norm_num; omega, r1⟩
    · by_cases r2 : IsPrimitiveRootMod (5 ^ 1 + 10 ^ 0) p
      · exact ⟨1, 0, by norm_num; omega, r2⟩
      · by_cases r3 : IsPrimitiveRootMod (5 ^ 0 + 10 ^ 1) p
        · exact ⟨0, 1, by norm_num; omega, r3⟩
        · by_cases r4 : IsPrimitiveRootMod (5 ^ 1 + 10 ^ 1) p
          · exact ⟨1, 1, by norm_num; omega, r4⟩
          · by_cases r5 : IsPrimitiveRootMod (5 ^ 2 + 10 ^ 0) p
            · exact ⟨2, 0, by norm_num; omega, r5⟩
            · exact h2 p hgt hp r1 r2 r3 r4 r5
  · exact h1 p hle hp h7

end OMA.R_oeis_a305048_R1
