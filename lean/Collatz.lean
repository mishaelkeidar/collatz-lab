def collatzStep (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

-- First formalized lemma from the journal:
-- n ≡ 1 (mod 4), n > 1  ⇒  three Collatz steps drop below n.
theorem descent_mod4 (n : Nat) (h : n % 4 = 1) (hn : 1 < n) :
    collatzStep (collatzStep (collatzStep n)) < n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k + 1 := ⟨n / 4, by omega⟩
  have hk : 0 < k := by omega
  have h1 : collatzStep (4 * k + 1) = 12 * k + 4 := by
    unfold collatzStep
    rw [if_neg (by omega)]
    omega
  have h2 : collatzStep (12 * k + 4) = 6 * k + 2 := by
    unfold collatzStep
    rw [if_pos (by omega)]
    omega
  have h3 : collatzStep (6 * k + 2) = 3 * k + 1 := by
    unfold collatzStep
    rw [if_pos (by omega)]
    omega
  rw [h1, h2, h3]
  omega
