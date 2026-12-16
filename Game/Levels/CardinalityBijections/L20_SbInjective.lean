import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 20
Title "定理18.3：構成した写像は単射"

Introduction "二つの入力が A* に属するかで四通りに分けます。既に証明した三つの補助定理を組み合わせます。"

/-- 定理18.3：構成した写像は単射。 -/
Statement {α β : Type*} (f : α → β) (g : β → α) (hf : Function.Injective f) : Function.Injective (TextII.sbMap f g) := by
  Hint "所属による場合分けを行う準備をします。"
  Hint (hidden := true) "入力例：`classical`。変数名は画面に合わせてください。"
  classical
  Hint "二つの入力と出力の等号を取ります。"
  Hint (hidden := true) "入力例：`intro a b hab`。変数名は画面に合わせてください。"
  intro a b hab
  Hint (strict := true) "a の所属で場合分けします。"
  Hint (hidden := true) "入力例：`by_cases ha : a ∈ TextII.sbStar f g`。変数名は画面に合わせてください。"
  by_cases ha : a ∈ TextII.sbStar f g
  Hint (strict := true) "a が中側の場合、b の所属で分けます。"
  Hint (hidden := true) "入力例：`by_cases hb : b ∈ TextII.sbStar f g`。変数名は画面に合わせてください。"
  by_cases hb : b ∈ TextII.sbStar f g
  Hint "両方とも中側の定理を適用します。"
  Hint (hidden := true) "入力例：`exact TextII.sbBothInside f g hf a b ha hb hab`。変数名は画面に合わせてください。"
  exact TextII.sbBothInside f g hf a b ha hb hab
  Hint "a が中側、b が外側なら矛盾します。"
  Hint (hidden := true) "入力例：`exact False.elim (TextII.sbMixed f g a b ha hb hab)`。変数名は画面に合わせてください。"
  exact False.elim (TextII.sbMixed f g a b ha hb hab)
  Hint (strict := true) "a が外側の場合、b の所属で分けます。"
  Hint (hidden := true) "入力例：`by_cases hb : b ∈ TextII.sbStar f g`。変数名は画面に合わせてください。"
  by_cases hb : b ∈ TextII.sbStar f g
  Hint "b が中側なので順番を逆にして矛盾を導きます。"
  Hint (hidden := true) "入力例：`exact False.elim (TextII.sbMixed f g b a hb ha hab.symm)`。変数名は画面に合わせてください。"
  exact False.elim (TextII.sbMixed f g b a hb ha hab.symm)
  Hint "両方が外側の場合の定理を適用します。"
  Hint (hidden := true) "入力例：`exact TextII.sbBothOutside f g a b ha hb hab`。変数名は画面に合わせてください。"
  exact TextII.sbBothOutside f g a b ha hb hab

NewTheorem TextII.sbMixed

Conclusion "ここで証明した内容を次の問題でも利用します。\n\n### 証明の流れとLeanの対応\n1. 古典論理の決定可能性を利用できるようにする。 所属による場合分けを行う準備をします。 Lean：`classical`\n2. 仮定を置くか、任意の対象を固定する。 二つの入力と出力の等号を取ります。 Lean：`intro a b hab`\n3. 命題の真偽で場合分けする。 a の所属で場合分けします。 Lean：`by_cases ha : a ∈ TextII.sbStar f g`\n4. 命題の真偽で場合分けする。 a が中側の場合、b の所属で分けます。 Lean：`by_cases hb : b ∈ TextII.sbStar f g`\n5. 得られた証明を現在の結論に適用する。 両方とも中側の定理を適用します。 Lean：`exact TextII.sbBothInside f g hf a b ha hb hab`\n6. 得られた証明を現在の結論に適用する。 a が中側、b が外側なら矛盾します。 Lean：`exact False.elim (TextII.sbMixed f g a b ha hb hab)`\n7. 命題の真偽で場合分けする。 a が外側の場合、b の所属で分けます。 Lean：`by_cases hb : b ∈ TextII.sbStar f g`\n8. 得られた証明を現在の結論に適用する。 b が中側なので順番を逆にして矛盾を導きます。 Lean：`exact False.elim (TextII.sbMixed f g b a hb ha hab.symm)`\n9. 得られた証明を現在の結論に適用する。 両方が外側の場合の定理を適用します。 Lean：`exact TextII.sbBothOutside f g a b ha hb hab`"
