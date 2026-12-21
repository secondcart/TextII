import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 29
Title "終域を正の偶数全体に変更する"

Introduction "
第28問と同じ計算で、終域を正の偶数全体 `TextII.positiveEvens` に絞ると、値の取り出し方はどう変わりますか。`y : TextII.positiveEvens` なら、内側の `↑y` は正の自然数 `y.val`、外側まで含む `↑↑y` は自然数 `y.val.val` です。
"

/-- 終域を正の偶数全体に変更する。 -/
Statement (n : TextII.PosNat) : (TextII.doubleToEvens n).val.val = 2 * n.val := by
  Hint "二重の部分型の値を展開します。"
  Hint (hidden := true) "入力例　`rfl`"
  rfl

NewDefinition TextII.positiveEvens TextII.doubleToEvens

Conclusion "
### 証明を振り返る
二重の部分型から所属の証明を一つずつ外すと、2 倍した自然数が残ります。第8回の `↑↑n` は最後に実数に変換していましたが、ここで最後に得る値の型は `ℕ` です。
"
