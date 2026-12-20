import LFWord

namespace LinFu

open Letter

def delSum (k : Int) : Word → (Word → Int) → Int
  | [], f => f []
  | D :: w, f => delSum k w (fun s => f (D :: s)) + k * delSum k w f
  | M :: w, f => delSum k w (fun s => f (M :: s))
  | T :: w, f => delSum k w (fun s => f (T :: s))

theorem delSum_append (k : Int) (w v : Word) (f : Word → Int) :
    delSum k (w ++ v) f = delSum k w (fun s => delSum k v (fun t => f (s ++ t))) := by
  induction w generalizing f with
  | nil => rfl
  | cons a w ih => cases a <;> simp only [List.cons_append, delSum, ih]

theorem delSum_add (k : Int) (w : Word) (f g : Word → Int) :
    delSum k w (fun s => f s + g s) = delSum k w f + delSum k w g := by
  induction w generalizing f g with
  | nil => rfl
  | cons a w ih =>
    cases a <;> simp only [delSum]
    · exact ih (fun s => f (T :: s)) (fun s => g (T :: s))
    · exact ih (fun s => f (M :: s)) (fun s => g (M :: s))
    · rw [ih (fun s => f (D :: s)) (fun s => g (D :: s)), ih f g, Int.mul_add]
      omega

theorem delSum_mul (k x : Int) (w : Word) (f : Word → Int) :
    delSum k w (fun s => x * f s) = x * delSum k w f := by
  induction w generalizing f with
  | nil => rfl
  | cons a w ih =>
    cases a <;> simp only [delSum]
    · exact ih (fun s => f (T :: s))
    · exact ih (fun s => f (M :: s))
    · rw [ih (fun s => f (D :: s)), ih f, Int.mul_add, Int.mul_left_comm k]

theorem delSum_comp (k x : Int) (w : Word) (f : Word → Int) :
    delSum k w (fun s => delSum x s f) = delSum (k+x) w f := by
  induction w generalizing f with
  | nil => rfl
  | cons a w ih =>
    cases a <;> simp only [delSum]
    · exact ih (fun s => f (T :: s))
    · exact ih (fun s => f (M :: s))
    · rw [delSum_add, delSum_mul, ih (fun s => f (D :: s)), ih f, Int.add_mul]
      omega

end LinFu
