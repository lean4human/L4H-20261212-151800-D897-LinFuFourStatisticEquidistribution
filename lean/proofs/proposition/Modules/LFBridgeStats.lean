import LFBridgePerm
import LFBridgeInv

namespace LinFu
open scoped Classical
variable {n : ℕ}

theorem bridge_prefix {f : Fin n → Fin n} {i : Fin n} {l r : List ℕ}
    (e : entries f = l ++ (f i).val :: r) (hl : l.length = i.val)
    (P : ℕ → Prop) :
    (∀ x ∈ l, P x) ↔ ∀ j : Fin n, j < i → P (f j).val := by
  constructor
  · intro h j hj
    have he := bridge_entries_some f j
    rw [e, List.getElem?_append_left (show j.val < l.length by rw [hl]; exact hj)] at he
    obtain ⟨h',hx⟩ := List.getElem?_eq_some_iff.mp he
    rw [← hx]
    exact h _ (List.getElem_mem _)
  · intro h x hx
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hx
    let u : Fin n := ⟨j,by omega⟩
    have he := bridge_entries_some f u
    rw [e, List.getElem?_append_left hj, List.getElem?_eq_getElem hj] at he
    rw [Option.some.inj he]
    exact h u (by change j < i.val; omega)

theorem bridge_suffix {f : Fin n → Fin n} {i : Fin n} {l r : List ℕ}
    (e : entries f = l ++ (f i).val :: r) (hl : l.length = i.val)
    (P : ℕ → Prop) :
    (∀ x ∈ r, P x) ↔ ∀ j : Fin n, i < j → P (f j).val := by
  constructor
  · intro h j hj
    have he := bridge_entries_some f j
    rw [bridge_tail_index _ _ _ _ _ e (by rw [hl]; exact hj)] at he
    obtain ⟨h',hx⟩ := List.getElem?_eq_some_iff.mp he
    rw [← hx]
    exact h _ (List.getElem_mem _)
  · intro h x hx
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hx
    have hn := congrArg List.length e
    simp only [entries_length, List.length_append, List.length_cons] at hn
    let u : Fin n := ⟨l.length + 1 + j,by omega⟩
    have he := bridge_entries_some f u
    rw [bridge_tail_index _ _ _ _ _ e (by dsimp [u]; omega),
      show u.val - (l.length + 1) = j by dsimp [u]; omega,
      List.getElem?_eq_getElem hj] at he
    rw [Option.some.inj he]
    exact h u (by change i.val < l.length + 1 + j; omega)

theorem bridge_top {f : Fin n → Fin n} {i : Fin n} {l r : List ℕ}
    (e : entries f = l ++ (f i).val :: r) (hl : l.length = i.val) :
    isTop l (f i).val ↔ ∃ j : Fin n, i.val = j.val + 1 ∧ f j < f i := by
  constructor
  · rintro ⟨u,x,h,ht⟩
    have hi : i.val = u.length + 1 := by simp [← hl,h]
    let j : Fin n := ⟨u.length, by omega⟩
    have hget := bridge_entries_some f j
    rw [e, List.getElem?_append_left (show j.val < l.length by rw [hl]; exact Nat.lt_of_succ_le hi.ge),
      h, List.getElem?_append_right (show u.length ≤ j.val from le_rfl)] at hget
    have hval : x = (f j).val := by simpa [j] using hget
    exact ⟨j,hi,(show (f j).val < (f i).val by rwa [← hval])⟩
  · rintro ⟨j,hj,ht⟩
    have hget := bridge_entries_some f j
    rw [e, List.getElem?_append_left (show j.val < l.length by omega)] at hget
    obtain ⟨u,v,hu,hv⟩ := (bridge_split_iff _ _ _).mp hget
    have hn := congrArg List.length hu
    simp only [List.length_append, List.length_cons] at hn
    have hem : v = [] := List.length_eq_zero_iff.mp (by omega)
    exact ⟨u,_,by rw [hu,hem],ht⟩

theorem perm_entries_right (π : Equiv.Perm (Fin n)) :
    frozenRight π = permRmin (entries π) := by
  apply entries_filter
  intro i
  obtain ⟨l,r,e,hl⟩ := (bridge_split_iff _ _ _).mp (bridge_entries_some π i)
  have hn := entries_nodup π
  rw [e] at hn
  rw [decide_eq_true_eq, e, permIsRmin_split hn]
  exact (bridge_suffix e hl (fun x => (π i).val < x)).symm

theorem perm_entries_max (π : Equiv.Perm (Fin n)) :
    Nat.card {i : Fin n // ∀ j : Fin n, i < j → π j < π i} = permRmax (entries π) := by
  apply entries_filter
  intro i
  obtain ⟨l,r,e,hl⟩ := (bridge_split_iff _ _ _).mp (bridge_entries_some π i)
  have hn := entries_nodup π
  rw [e] at hn
  rw [decide_eq_true_eq, e, permIsRmax_split hn]
  exact (bridge_suffix e hl (fun x => x < (π i).val)).symm

theorem perm_entries_M (π : Equiv.Perm (Fin n)) :
    Nat.card {i : Fin n // ∀ j : Fin n, j < i → π i < π j} =
      (permWord (entries π)).count .M := by
  rw [permWord, entries_length]
  refine (Nat.card_congr (Equiv.subtypeEquiv (q := fun v =>
    permLetter (entries π) v.val = .M) π ?_)).trans ?_
  · intro i
    obtain ⟨l,r,e,hl⟩ := (bridge_split_iff _ _ _).mp (bridge_entries_some π i)
    have hn := entries_nodup π
    rw [e] at hn
    rw [e, permLetter_split hn]
    refine (bridge_prefix e hl (fun x => (π i).val < x)).symm.trans ?_
    by_cases h : ∀ x ∈ l, (π i).val < x
    · have hn' : ¬ isTop l (π i).val := by
        rintro ⟨u,x,hx,ht⟩
        exact Nat.lt_asymm ht (h x (by simp [hx]))
      simp [hn']
    · split <;> simp [h]
  · exact entries_letters _ _ _ (fun _ => Iff.rfl)

def bridgeAsc (π : Equiv.Perm (Fin n)) (i : Fin n) :=
  ∃ j : Fin n, j.val = i.val + 1 ∧ π i < π j

def bridgeAscTop (π : Equiv.Perm (Fin n)) (i : Fin n) :=
  ∃ j : Fin n, i.val = j.val + 1 ∧ π j < π i

theorem bridge_asc_card (π : Equiv.Perm (Fin n)) :
    Nat.card {i // bridgeAsc π i} = Nat.card {j // bridgeAscTop π j} := by
  apply Nat.card_congr
  let f (i : {i // bridgeAsc π i}) : {j // bridgeAscTop π j} :=
    ⟨i.property.choose, i.val, i.property.choose_spec⟩
  have hf (i : {i // bridgeAsc π i}) : (f i).val.val = i.val.val + 1 :=
    i.property.choose_spec.1
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro i j hij
    apply Subtype.ext
    apply Fin.ext
    have h := hf i
    rw [hij, hf] at h
    exact Nat.succ.inj h.symm
  · intro j
    obtain ⟨i,hi,hij⟩ := j.property
    let a : {i // bridgeAsc π i} := ⟨i,j.val,hi,hij⟩
    exact ⟨a, Subtype.ext (Fin.ext ((hf a).trans hi.symm))⟩

theorem perm_entries_T (π : Equiv.Perm (Fin n)) :
    Nat.card {i // bridgeAsc π i} = (permWord (entries π)).count .T := by
  rw [bridge_asc_card, permWord, entries_length]
  refine (Nat.card_congr (Equiv.subtypeEquiv (q := fun v =>
    permLetter (entries π) v.val = .T) π ?_)).trans ?_
  · intro i
    obtain ⟨l,r,e,hl⟩ := (bridge_split_iff _ _ _).mp (bridge_entries_some π i)
    have hn := entries_nodup π
    rw [e] at hn
    rw [e, permLetter_split hn]
    refine (bridge_top e hl).symm.trans ?_
    by_cases h : isTop l (π i).val
    · simp [h]
    · simp only [h, ite_false]
      split <;> simp
  · exact entries_letters _ _ _ (fun _ => Iff.rfl)

noncomputable def frozenPermStats (π : Equiv.Perm (Fin n)) :=
  (frozenRight π,
   Nat.card {i : Fin n // ∀ j : Fin n, j < i → π i < π j},
   Nat.card {i : Fin n // ∀ j : Fin n, i < j → π j < π i},
   Nat.card {i // bridgeAsc π i})

theorem perm_entries_card (n a b c d : ℕ) :
    Nat.card {π : Equiv.Perm (Fin n) // frozenPerm π ∧ frozenPermStats π = (a,b,c,d)} =
    Nat.card {p : List ℕ // p.length = n ∧ permOK p ∧ permRmin p = a ∧
      (permWord p).count .M = b ∧ permRmax p = c ∧ (permWord p).count .T = d} := by
  apply Nat.card_congr
  apply entries_equiv (fun π : Equiv.Perm (Fin n) => ⇑π) _ _ (fun _ _ h => Equiv.ext (congrFun h))
  · intro π
    simp only [entries_length, true_and, permOK_iff_entries, frozenPermStats,
      Prod.mk.injEq, perm_entries_right, perm_entries_M, perm_entries_max, perm_entries_T]
  · intro p h
    exact perm_entries_exists p h.1 h.2.1

end LinFu
