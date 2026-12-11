import Mathlib

def wishpool_target_prop : Prop :=
  let distinctClockwise (a b c d : Fin 3) : Prop :=
    [((b.val : ℤ) - (a.val : ℤ)),
     ((d.val : ℤ) - (b.val : ℤ)),
     ((c.val : ℤ) - (d.val : ℤ)),
     ((a.val : ℤ) - (c.val : ℤ))].Pairwise (· ≠ ·)
  let tableEntry (n k : ℕ) : ℚ :=
    (Nat.card {X : Matrix (Fin (n + 1)) (Fin (k + 1)) (Fin 3) //
      ∀ (i : Fin n) (j : Fin k),
        distinctClockwise (X i.castSucc j.castSucc) (X i.castSucc j.succ)
          (X i.succ j.castSucc) (X i.succ j.succ)} : ℚ) / 4
  (∀ m : ℕ, tableEntry (m + 3) 1 = 2 * tableEntry (m + 1) 1) ∧
    (∀ k : ℕ, 2 ≤ k → k ≤ 7 → ∀ m : ℕ,
      tableEntry (m + 4) k =
        tableEntry (m + 3) k + 2 * tableEntry (m + 2) k - 2 * tableEntry (m + 1) k)
