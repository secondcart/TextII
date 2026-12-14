import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 20
Title "定理18.3：構成した写像は単射"

Introduction "二つの入力が A* に属するかで四通りに分けます。既に証明した三つの補助定理を組み合わせます。"

/-- 定理18.3：構成した写像は単射。 -/
Statement {α β : Type*} (f : α → β) (g : β → α) (hf : Function.Injective f) : Function.Injective (TextII.sbMap f g) := by
  Hint "所属による場合分けを行う準備をします。"
  classical
  Hint "二つの入力と出力の等号を取ります。"
  intro a b hab
  Hint "a の所属で場合分けします。"
  by_cases ha : a ∈ TextII.sbStar f g
  Hint "a が中側の場合、b の所属で分けます。"
  by_cases hb : b ∈ TextII.sbStar f g
  Hint "両方とも中側の定理を適用します。"
  exact TextII.sbBothInside f g hf a b ha hb hab
  Hint "a が中側、b が外側なら矛盾します。"
  exact False.elim (TextII.sbMixed f g a b ha hb hab)
  Hint "a が外側の場合、b の所属で分けます。"
  by_cases hb : b ∈ TextII.sbStar f g
  Hint "b が中側なので順番を逆にして矛盾を導きます。"
  exact False.elim (TextII.sbMixed f g b a hb ha hab.symm)
  Hint "両方が外側の場合の定理を適用します。"
  exact TextII.sbBothOutside f g a b ha hb hab

NewTheorem TextII.sbMixed

Conclusion "ここで証明した内容を次の問題でも利用します。"
