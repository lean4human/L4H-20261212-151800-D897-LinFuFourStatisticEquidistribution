import Mathlib

def wishpool_target_prop : Prop := (
∀ n : ℕ, 0 < n →
  let avoidsPermutationPattern (π : Equiv.Perm (Fin n)) : Prop :=
    ¬ ∃ i j k l : Fin n,
      j.val = i.val + 1 ∧ j < k ∧ k < l ∧
        π k < π i ∧ π i < π j ∧ π j < π l
  let isAvoidingInversionSequence (e : Fin n → Fin n) : Prop :=
    (∀ i : Fin n, (e i).val ≤ i.val) ∧
      ¬ ∃ i j k : Fin n, i < j ∧ j < k ∧ e i = e j ∧ e k < e i
  let rightToLeftMinima (w : Fin n → Fin n) : ℕ :=
    Nat.card {i : Fin n // ∀ j : Fin n, i < j → w i < w j}
  let permutationStatistics (π : Equiv.Perm (Fin n)) : ℕ × ℕ × ℕ × ℕ :=
    (rightToLeftMinima π,
      Nat.card {i : Fin n // ∀ j : Fin n, j < i → π i < π j},
      Nat.card {i : Fin n // ∀ j : Fin n, i < j → π j < π i},
      Nat.card {i : Fin n // ∃ j : Fin n, j.val = i.val + 1 ∧ π i < π j})
  let inversionStatistics (e : Fin n → Fin n) : ℕ × ℕ × ℕ × ℕ :=
    (Nat.card {i : Fin n // (e i).val = 0},
      Nat.card {i : Fin n // (e i).val = i.val},
      rightToLeftMinima e,
      n - Nat.card (Set.range e))
  ∀ a b c d : ℕ,
    Nat.card {π : Equiv.Perm (Fin n) //
      avoidsPermutationPattern π ∧ permutationStatistics π = (a, b, c, d)} =
    Nat.card {e : Fin n → Fin n //
      isAvoidingInversionSequence e ∧ inversionStatistics e = (a, b, c, d)}

)
