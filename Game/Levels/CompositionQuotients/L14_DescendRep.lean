import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 14
Title "代表元を替えて値を計算する"

Introduction "
第13問の `Quotient.lift (s := s) f h` に `TextII.descend s f h` と名前を付けます。入力には a の類を渡し、出力は同じ類の別の代表元 b で計算します。計算規則のあと、どの仮定が必要でしょうか。
"

/-- 代表元を替えて値を計算する。 -/
Statement {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) (a b : α) (hab : s.r a b) : TextII.descend s f h (TextII.projection s a) = f b := by
  Hint "まず、射影した {a} について第13問の計算規則を使います。`TextII.descendOnRep` がこの形の等式です。"
  Hint (hidden := true) "入力例　`rw [TextII.descendOnRep]`"
  rw [TextII.descendOnRep]
  Hint "同値な {a} と {b} で {f} の値が一致することを、どの仮定から得られますか。"
  Hint (hidden := true) "入力例　`exact {h} {a} {b} {hab}`"
  exact h a b hab

NewDefinition TextII.descend
NewTheorem TextII.descendOnRep

Conclusion "
### 証明を振り返る
射影した a の類での値は、計算規則により `f a` です。ここから `f b` に移るには、代表元が同値であることと、同値な入力で値が一致するという仮定の両方が必要です。
"
