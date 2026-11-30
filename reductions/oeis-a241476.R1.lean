import OMAStatements.S_oeis_a241476

/-!
Reduction of OEIS A241476 (via Zhi-Wei Sun's conjecture A239957(i): every prime p has a
primitive root below p of the form k^2 + 1) to the finite range p <= 1000 and a strengthened
open tail p > 1000 where none of 2, 5, 10, 17, 26 (k = 1, 2, 3, 4, 5) is a primitive root
modulo p.
-/
-- Credit: @gblacher2

open OMA.S_oeis_a241476

namespace OMA.R_oeis_a241476_R1

/-- The finite range p <= 1000. -/
def H1 : Prop :=
  ∀ p : ℕ, p ≤ 1000 → Nat.Prime p →
    ∃ k : ℕ, k ^ 2 + 1 < p ∧ IsPrimitiveRootMod (k ^ 2 + 1) p

/-- The strengthened open tail: primes p > 1000 for which k = 1, 2, 3, 4, 5 do not give primitive roots. -/
def H2 : Prop :=
  ∀ p : ℕ, 1000 < p → Nat.Prime p →
    ¬ IsPrimitiveRootMod 2 p →
    ¬ IsPrimitiveRootMod 5 p →
    ¬ IsPrimitiveRootMod 10 p →
    ¬ IsPrimitiveRootMod 17 p →
    ¬ IsPrimitiveRootMod 26 p →
    ∃ k : ℕ, k ^ 2 + 1 < p ∧ IsPrimitiveRootMod (k ^ 2 + 1) p

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a241476.main := by
  intro h1 h2 p hp
  rcases Nat.lt_or_ge 1000 p with hgt | hle
  · by_cases hr1 : IsPrimitiveRootMod 2 p
    · exact ⟨1, by norm_num <;> omega, hr1⟩
    · by_cases hr2 : IsPrimitiveRootMod 5 p
      · exact ⟨2, by norm_num <;> omega, hr2⟩
      · by_cases hr3 : IsPrimitiveRootMod 10 p
        · exact ⟨3, by norm_num <;> omega, hr3⟩
        · by_cases hr4 : IsPrimitiveRootMod 17 p
          · exact ⟨4, by norm_num <;> omega, hr4⟩
          · by_cases hr5 : IsPrimitiveRootMod 26 p
            · exact ⟨5, by norm_num <;> omega, hr5⟩
            · exact h2 p hgt hp hr1 hr2 hr3 hr4 hr5
  · exact h1 p hle hp

end OMA.R_oeis_a241476_R1
