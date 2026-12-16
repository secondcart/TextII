import Game.Topics.Relations

World "Relations"
Level 7
Title "等号の反射性"

Introduction "
RelRefl R は任意の a について R a a が成立することです。fun a b : α => a = b は等号を関係として表す関数です。
"

/-- 等号の反射性。 -/
Statement {α : Type*} : TextII.RelRefl (fun a b : α => a = b) := by
  Hint (strict := true) "反射性の定義を展開します。"
  Hint (hidden := true) (strict := true) "入力例　`unfold TextII.RelRefl`"
  unfold TextII.RelRefl
  Hint (strict := true) "任意の a を導入します。"
  Hint (hidden := true) (strict := true) "入力例　`intro a`"
  intro a
  Hint (strict := true) "{a} = {a} は反射律で成立します。"
  Hint (hidden := true) (strict := true) "入力例　`rfl`"
  rfl

NewDefinition TextII.RelRefl

Conclusion "
### 証明を振り返る
等号を関係に選ぶと、反射性の主張は「すべての a について a = a」となります。二つの場所に同じ元を入れるのが要点です。
"
