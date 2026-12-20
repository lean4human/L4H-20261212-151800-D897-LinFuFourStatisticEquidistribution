import LFPermEnds

namespace LinFu
open Letter

private theorem instantiateScan {s : List Nat} {w : Word} {m : Nat}
    (hd : DecValues (s ++ [m])) (hl : s.length = w.length) (q : Int) (f : Nat → Int) :
    PScan s w (pTotal s w m q f)
      (fun a b c => pG q a b * permSum q (T :: c) f) (q * pB q w * f 1) := by
  constructor
  · intro u v e a b c x i ht
    exact pTotal_split hd q f ht
  · intro u e a c x i ht hi
    apply pTotal_zero (s := s) (w := w) (u := u) (v := [x]) hd q f
    intro l r h hu hv
    exact hi (h.first ht hu (hv (List.mem_singleton.mpr rfl)))
  · intro u v e a b c x y ht
    apply pTotal_zero (s := s) (w := w) (u := u ++ [x]) (v := y :: v) hd q f
    intro l r h hu hv
    exact h.noT ht (hu (List.mem_append_right _ List.mem_cons_self)) (hv List.mem_cons_self)
  · intro u v e a b c x ht
    apply pTotal_zero (s := s) (w := w) (u := u) (v := v ++ [x]) hd q f
    intro l r h _ hv
    exact h.noM ht (hv (List.mem_append_right _ List.mem_cons_self))
  · intro u a ht
    exact pTotal_base hd hl q f ht
  · intro A B C a b c y ht hl' ha hb hbt hcm
    exact pTotal_done hd q f ht hl' ha hb hbt hcm

private theorem scanStart {s : List Nat} {w : Word}
    {G : List Nat → List Nat → Int} {F : Word → Word → Word → Int} {z : Int}
    (h : PScan s w G F z) (ht : PTrace s w [] [] s [] [] w) :
    G [] [] = z + splitSum w F := by
  simpa only [List.nil_append] using h.go ht

theorem permSum_split (q : Int) (w : Word) (f : Nat → Int) :
    permSum q w f = q * pB q w * f 1 +
      splitSum w (fun a b c => pG q a b * permSum q (T :: c) f) := by
  obtain ⟨s,m,hd,hl⟩ := decExists w.length
  have h := instantiateScan (w := w) hd hl q f
  have ht := PTrace.start (w := w) (decAppend hd).1 hl
  exact (pTotal_start (w := w) hd hl q f).symm.trans (scanStart h ht)

end LinFu
