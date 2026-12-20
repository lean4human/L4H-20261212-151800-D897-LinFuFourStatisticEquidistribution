import LFWord

namespace LinFu

open Letter

def shSum : Word → (Word → Word → Int) → Int
  | [], f => f [] []
  | T :: xs, f => shSum xs fun b c => f b (T :: c)
  | M :: xs, f => shSum xs fun b c => f (M :: b) c
  | D :: xs, f =>
      (shSum xs fun b c => f (D :: b) c) +
      (shSum xs fun b c => f b (D :: c))

def splitSum : Word → (Word → Word → Word → Int) → Int
  | [], _ => 0
  | T :: xs, f =>
      (shSum xs fun b c => f [] b c) +
      (splitSum xs fun a b c => f (T :: a) b c)
  | M :: xs, f => splitSum xs fun a b c => f (M :: a) b c
  | D :: xs, f => splitSum xs fun a b c => f (D :: a) b c

theorem shSum_add (w : Word) (f g : Word → Word → Int) :
    shSum w (fun b c => f b c + g b c) = shSum w f + shSum w g := by
  induction w generalizing f g with
  | nil => rfl
  | cons x w ih =>
    cases x <;> simp only [shSum]
    · exact ih (fun b c => f b (T :: c)) (fun b c => g b (T :: c))
    · exact ih (fun b c => f (M :: b) c) (fun b c => g (M :: b) c)
    · rw [ih (fun b c => f (D :: b) c) (fun b c => g (D :: b) c),
          ih (fun b c => f b (D :: c)) (fun b c => g b (D :: c))]
      omega

theorem shSum_append (w : Word) (x : Letter) (f : Word → Word → Int) :
    shSum (w ++ [x]) f = shSum w (fun b c => shSum [x] fun i j => f (b ++ i) (c ++ j)) := by
  induction w generalizing f with
  | nil => rfl
  | cons y w ih =>
    cases y <;> simp only [List.cons_append, shSum, ih]

theorem splitSum_append (w : Word) (x : Letter) (f : Word → Word → Word → Int) :
    splitSum (w ++ [x]) f =
      splitSum w (fun a b c => shSum [x] fun i j => f a (b ++ i) (c ++ j)) +
      (if x = T then f w [] [] else 0) := by
  induction w generalizing f with
  | nil => cases x <;> simp [splitSum, shSum]
  | cons y w ih =>
    cases y <;> simp only [List.cons_append, splitSum, ih, shSum_append, Int.add_assoc]

end LinFu
