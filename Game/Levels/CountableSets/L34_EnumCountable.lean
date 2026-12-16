import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 34
Title "全射による列挙から可算性"

Introduction "
同じ値が何度も現れる列挙から単射を作るには、各値が最初に現れる番号を選びます。値の存在と最小性を区別しましょう。

ここで示すのは `Countable α` です。
"

/-- 全射による列挙から可算性。 -/
Statement {α : Type*} (e : ℕ → α) (he : Function.Surjective e) : Countable α := by
  Hint (strict := true) "最初に現れる番号への単射を利用します。"
  Hint (hidden := true) (strict := true) "入力例　`exact Function.Injective.countable (TextII.firstIndexInj {e} {he})`"
  exact Function.Injective.countable (TextII.firstIndexInj e he)

NewTheorem TextII.firstIndexInj

Conclusion "
### 証明を振り返る
全射による列挙ならどの元も少なくとも一度は現れます。元ごとに最初の出現番号を割り当てれば、異なる元には異なる番号が付きます。
"
