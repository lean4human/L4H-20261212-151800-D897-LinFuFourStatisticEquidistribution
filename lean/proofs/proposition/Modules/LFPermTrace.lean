import LFPermFirst

namespace LinFu
open Letter

structure PTrace (s : List Nat) (w : Word) (u v e : List Nat) (a b c : Word) : Prop where
  part : s.Perm (u ++ v ++ e)
  dl : DecValues (u ++ e)
  dr : DecValues (v ++ e)
  lu : u.length = a.length
  lv : v.length = b.length
  le : e.length = c.length
  letters : ∀ f : Nat → Letter,
    s.map f = w ↔ u.map f = a ∧ v.map f = b ∧ e.map f = c

variable {s u v e : List Nat} {w a b c : Word} {x : Nat} {i : Letter}

theorem PTrace.start (hs : DecValues s) (h : s.length = w.length) :
    PTrace s w [] [] s [] [] w :=
  ⟨.refl _,hs,hs,rfl,rfl,h,fun _ => by simp⟩

theorem PTrace.left (h : PTrace s w u v (x :: e) a b (i :: c)) :
    PTrace s w (u ++ [x]) v e (a ++ [i]) b c := by
  refine ⟨?_,by simpa using h.dl,?_,by simp [h.lu],h.lv,Nat.succ.inj h.le,?_⟩
  · simp only [List.append_assoc,List.cons_append,List.nil_append]
    have hp := h.part
    rw [List.append_assoc] at hp
    exact hp.trans (List.Perm.append_left u (List.perm_middle))
  · unfold DecValues
    exact List.Pairwise.sublist (List.Sublist.append_left (List.Sublist.cons x (.refl e)) v) h.dr
  · intro f
    rw [h.letters,List.map_cons,List.cons.injEq,List.map_append,List.map_singleton]
    constructor
    · rintro ⟨hu,hv,hi,hc⟩
      exact ⟨by rw [hu,hi],hv,hc⟩
    · rintro ⟨hl,hv,hc⟩
      obtain ⟨hu,hi⟩ := List.append_inj hl (by simp [h.lu])
      exact ⟨hu,hv,(List.cons.inj hi).1,hc⟩

theorem PTrace.right (h : PTrace s w u v (x :: e) a b (i :: c)) :
    PTrace s w u (v ++ [x]) e a (b ++ [i]) c := by
  refine ⟨by simpa using h.part,?_,by simpa using h.dr,h.lu,by simp [h.lv],Nat.succ.inj h.le,?_⟩
  · unfold DecValues
    exact List.Pairwise.sublist (List.Sublist.append_left (List.Sublist.cons x (.refl e)) u) h.dl
  · intro f
    rw [h.letters,List.map_cons,List.cons.injEq,List.map_append,List.map_singleton]
    constructor
    · rintro ⟨hu,hv,hi,hc⟩
      exact ⟨hu,by rw [hv,hi],hc⟩
    · rintro ⟨hu,hr,hc⟩
      obtain ⟨hv,hi⟩ := List.append_inj hr (by simp [h.lv])
      exact ⟨hu,hv,(List.cons.inj hi).1,hc⟩

theorem PTrace.head (h : PTrace s w u v (x :: e) a b (i :: c))
    {f : Nat → Letter} (hw : s.map f = w) : f x = i :=
  (List.cons.inj (((h.letters f).mp hw).2.2)).1

theorem decAppend {l r : List Nat} (hd : DecValues (l ++ r)) :
    DecValues l ∧ DecValues r ∧ ∀ y ∈ l, ∀ z ∈ r, z < y :=
  List.pairwise_append.mp hd

theorem decMin {m : Nat} (hd : DecValues (s ++ [m])) : ∀ x ∈ s, m < x :=
  fun _ hx => (decAppend hd).2.2 _ hx _ (by simp)

theorem decAppendMin {m : Nat} (hd : DecValues s) (hm : ∀ x ∈ s, m < x) :
    DecValues (s ++ [m]) :=
  List.pairwise_append.mpr ⟨hd,by simp,by simpa using hm⟩

end LinFu
