import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 34
Title "全射による列挙から可算性"

Introduction "
第33問の単射は、どの型からどの型へ向かっていますか。列挙に重複がある場合にも第1問の可算性を得られるか確かめます。
"

/-- 全射による列挙から可算性。 -/
Statement {α : Type*} (e : ℕ → α) (he : Function.Surjective e) : Countable α := by
  Hint "最初に現れる番号への単射を利用します。"
  Hint (hidden := true) "入力例　`exact Function.Injective.countable (TextII.firstIndexInj {e} {he})`"
  exact Function.Injective.countable (TextII.firstIndexInj e he)

NewTheorem TextII.firstIndexInj

Conclusion "
### 証明を振り返る
最初の位置を取ると α から ℕ への単射が得られます。ℕ は可算なので `Function.Injective.countable` が使えます。もとの列挙が単射である必要はありません。
"
