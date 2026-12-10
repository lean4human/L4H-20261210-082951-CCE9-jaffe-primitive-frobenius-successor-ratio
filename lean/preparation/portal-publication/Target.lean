import Mathlib

-- Definitions adapted from TrureTuring at 1161e97e2525bf5f234321685d4420c8c52f30a4.

/-- An integer represented using coprime nonnegative coefficients. -/
def JaffePrimitiveFrobenius.Represented (a b n : ℤ) : Prop :=
  ∃ x y : ℤ, 0 ≤ x ∧ 0 ≤ y ∧ x.natAbs.Coprime y.natAbs ∧ a * x + b * y = n

def JaffePrimitiveFrobenius.missing (a b : ℤ) : Set ℤ :=
  {n | ¬ JaffePrimitiveFrobenius.Represented a b n}

/-- The greatest missing integer, or positive infinity if no greatest one exists. -/
noncomputable def JaffePrimitiveFrobenius.sourceG (a b : ℤ) : EReal :=
  by
    classical
    exact if h : ∃ m, IsGreatest (JaffePrimitiveFrobenius.missing a b) m then
      (((h.choose : ℤ) : ℝ) : EReal)
    else ⊤

/-- The least integer above b that is coprime to a. -/
noncomputable def JaffePrimitiveFrobenius.successor (a b : ℤ) : ℤ :=
  sInf {c : ℤ | b < c ∧ a.natAbs.Coprime c.natAbs}

/-- Jaffe's Conjecture 7.3. -/
def wishpool_target_prop : Prop :=
  ∀ a b : ℤ, 3 ≤ a → 3 ≤ b → a.natAbs.Coprime b.natAbs →
    JaffePrimitiveFrobenius.sourceG a (JaffePrimitiveFrobenius.successor a b) /
      JaffePrimitiveFrobenius.sourceG a b ≤ 5
