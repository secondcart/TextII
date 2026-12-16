import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 56
Title "総仕上げ：共通列挙規則から可算性"

Introduction "教科書の数学的議論では共通規則により可算選択を回避します。このLeanコード全体が選択公理に依存しないという意味ではありません。"

/-- 総仕上げ：共通列挙規則から可算性。 -/
Statement : Countable ℚ := by
  Hint "各行の列挙を別々に選ぶのではなく共通規則の全射を利用します。"
  Hint (hidden := true) "入力例：`exact Function.Surjective.countable TextII.commonEnumerationSurj`。変数名は画面に合わせてください。"
  exact Function.Surjective.countable TextII.commonEnumerationSurj

NewTheorem TextII.commonEnumerationSurj

Conclusion "証明完了。ここで確認した内容を次の問題でも利用します。\n\n### 証明の流れとLeanの対応\n1. 得られた証明を現在の結論に適用する。 各行の列挙を別々に選ぶのではなく共通規則の全射を利用します。 Lean：`exact Function.Surjective.countable TextII.commonEnumerationSurj`"
