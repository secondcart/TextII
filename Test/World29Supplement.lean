import Game.Topics.AdvancedExercises

open Set
namespace TextII

-- 商型の除去原理を直接利用する別解。
example {α β : Type*} (s : Setoid α) (f : α → β)
    (h : ∀ a b : α, s.r a b → f a = f b)
    (hf : ∀ a b : α, f a = f b → s.r a b) :
    Function.Injective (TextII.descend s f h) := by
  intro x y
  refine Quotient.inductionOn x ?_
  intro a
  refine Quotient.inductionOn y ?_
  intro b hab
  change f a = f b at hab
  exact Quotient.sound (hf a b hab)

#eval ([1,3,1,5] : List ℕ).toFinset
#check TextII.descendInjIff
#check TextII.descendSurjIff
#check TextII.finiteSubsetsCountable
#check TextII.planeLineSameSize
#print axioms TextII.finiteSubsetsCountable
#print axioms TextII.planeLineSameSize

end TextII
