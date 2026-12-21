import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 9
Title "後続写像は単射を与える"

Introduction "
第17回第44・45問の後続写像は全射ではありませんでした。第8問の比較に使うには、何が分かっていれば十分ですか。
"

/-- 後続写像は単射を与える。 -/
Statement : TextII.SizeLE ℕ ℕ := by
  Hint "既に証明した後続写像の単射性を利用します。"
  Hint (hidden := true) "入力例　`exact TextII.sizeLEOfInj Nat.succ TextII.succInjective`"
  exact TextII.sizeLEOfInj Nat.succ TextII.succInjective

NewTheorem TextII.sizeLEOfInj

Conclusion "
### 証明を振り返る
後続写像で異なる入力は異なる出力に移ります。出力に 0 が現れなくても、自然数全体から自然数全体への単射として使えます。
"
