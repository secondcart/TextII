import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 56
Title "総仕上げ：共通列挙規則から可算性"

Introduction "
数学的議論では共通規則により可算選択を回避します。このLeanコード全体が選択公理に依存しないという意味ではありません。
"

/-- 総仕上げ：共通列挙規則から可算性。 -/
Statement : Countable ℚ := by
  Hint (strict := true) "各行の列挙を別々に選ぶのではなく共通規則の全射を利用します。"
  Hint (hidden := true) (strict := true) "入力例　`exact Function.Surjective.countable TextII.commonEnumerationSurj`"
  exact Function.Surjective.countable TextII.commonEnumerationSurj

NewTheorem TextII.commonEnumerationSurj

Conclusion "
### 証明を振り返る
正の分母を指定し、整数の列挙から分子を選べばすべての有理数を作れます。分母ごとに同じ規則を使えるため、二つの番号で全体を列挙できます。
"
