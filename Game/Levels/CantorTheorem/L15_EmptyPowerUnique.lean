import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 15
Title "空の型の部分集合は空集合だけ"

Introduction "
第14問で `Set Empty` の元を一つ見つけました。もう一つ、所属の仕方が違う部分集合を作れるでしょうか。

集合の外延性で導入する `x` の型に注目してください。
"

/-- 空の型の部分集合は空集合だけ。 -/
Statement (S : Set Empty) : S = ∅ := by
  Hint "外延性で集合の等号を、一つの元について所属条件を比べる問題に変えます。"
  Hint (hidden := true) "入力例　`ext x`"
  ext x
  Hint "{x} の型は `Empty` です。場合分けをすると、いくつの場合が残るでしょうか。"
  Hint (hidden := true) "入力例　`cases {x}`"
  cases x

Conclusion "
### 証明を振り返る
二つの部分集合に違いがあれば、どちらか一方にだけ属する `x : Empty` が必要です。`Empty` にはそのような元が一つもないので、すべての部分集合が `∅` に一致します。
"
