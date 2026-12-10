import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (p : ℕ), p.Prime → Odd p →
    ∀ (K : Type) [Field K] [Fintype K] [CharP K p],
      Fintype.card K = p ^ 2 →
      ∀ lam : K, orderOf lam = Fintype.card K - 1 →
        ∃ (L : Type) (_ : Field L) (_ : Fintype L) (_ : Algebra K L), ∃ α : L,
          Module.finrank K L = p ∧
            minpoly K α = Polynomial.X ^ p + Polynomial.X + Polynomial.C lam ∧
            orderOf α = Fintype.card L - 1
