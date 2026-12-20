import LFWord
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.FinRange
import Mathlib.Data.Fintype.Perm

namespace LinFu

def entries {n : ℕ} (f : Fin n → Fin n) : List ℕ :=
  List.ofFn (fun i => (f i).val)

@[simp] theorem entries_length {n : ℕ} (f : Fin n → Fin n) :
    (entries f).length = n := by simp [entries]

@[simp] theorem entries_val {n : ℕ} (f : Fin n → Fin n) (i : Fin n) :
    (entries f)[i.val]'(by simp) = (f i).val := by simp [entries]

open scoped Classical

theorem entries_injective {n : ℕ} :
    Function.Injective (@entries n) := by
  intro f g h
  funext i
  apply Fin.ext
  have e := congrArg (fun l : List ℕ => l[i.val]?) h
  simpa only [List.getElem?_eq_getElem (show i.val < (entries f).length by simp),
    List.getElem?_eq_getElem (show i.val < (entries g).length by simp),
    entries_val, Option.some.injEq] using e

theorem exists_entries {n : ℕ} (p : List ℕ) (h : p.length = n)
    (hb : ∀ x ∈ p, x < n) :
    ∃ f : Fin n → Fin n, entries f = p := by
  subst n
  refine ⟨fun i => ⟨p[i.val], hb _ (List.getElem_mem i.isLt)⟩, ?_⟩
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    simp [entries]

theorem entries_mem {n : ℕ} (f : Fin n → Fin n) (x : ℕ) :
    x ∈ entries f ↔ ∃ i, (f i).val = x := by
  simp [entries, List.mem_ofFn]

noncomputable def entries_equiv {α : Type} {n : ℕ} (F : α → Fin n → Fin n)
    (P : α → Prop) (Q : List ℕ → Prop) (hin : Function.Injective F)
    (hiff : ∀ a, P a ↔ Q (entries (F a)))
    (hsur : ∀ p, Q p → ∃ a, entries (F a) = p) :
    {a // P a} ≃ {p // Q p} :=
  Equiv.ofBijective (fun a => ⟨entries (F a.val), (hiff a.val).mp a.property⟩)
    ⟨by
       intro a b h
       exact Subtype.ext (hin (entries_injective (congrArg Subtype.val h))),
     by
       intro p
       obtain ⟨a, ha⟩ := hsur p.val p.property
       exact ⟨⟨a, (hiff a).mpr (ha.symm ▸ p.property)⟩, Subtype.ext ha⟩⟩

theorem index_card {n : ℕ} (P : Fin n → Prop) (b : Fin n → Bool)
    (hb : ∀ i, P i ↔ b i = true) :
    Nat.card {i // P i} = ((List.finRange n).filter b).length := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter b), List.toFinset_filter]
  apply congrArg Finset.card
  ext i
  simp [hb]

theorem entries_filter {n : ℕ} (f : Fin n → Fin n) (P : Fin n → Prop) (b : ℕ → Bool)
    (hb : ∀ i, P i ↔ b (f i).val = true) :
    Nat.card {i // P i} = ((entries f).filter b).length := by
  rw [index_card P _ hb, entries, List.ofFn_eq_map, List.filter_map, List.length_map]
  rfl

theorem range_as_map (n : ℕ) : List.range n = (List.finRange n).map Fin.val := by
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    simp

theorem entries_letters {n : ℕ} (P : Fin n → Prop) (g : ℕ → Letter) (u : Letter)
    (h : ∀ i, P i ↔ g i.val = u) :
    Nat.card {i // P i} = ((List.range n).reverse.map g).count u := by
  rw [index_card P (fun i => g i.val == u) (by simpa using h), List.map_reverse,
    List.count_reverse, range_as_map, List.map_map, List.count_eq_countP,
    List.countP_eq_length_filter, List.filter_map, List.length_map]
  rfl

end LinFu
