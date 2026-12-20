import LFBridgeStats

namespace LinFu

theorem bridge (n : ℕ) (h : ∀ a b c d : ℕ,
    Nat.card {p : List ℕ // p.length = n ∧ permOK p ∧ permRmin p = a ∧
      (permWord p).count .M = b ∧ permRmax p = c ∧ (permWord p).count .T = d} =
    Nat.card {p : List ℕ // p.length = n ∧ InvOK p ∧ invZeros p = a ∧
      (invWord p).count .M = b ∧ invRight p = c ∧ (invWord p).count .T = d}) :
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
      isAvoidingInversionSequence e ∧ inversionStatistics e = (a, b, c, d)} := by
  exact fun a b c d => (perm_entries_card n a b c d).trans
    ((h a b c d).trans (inv_entries_card n a b c d).symm)

end LinFu
