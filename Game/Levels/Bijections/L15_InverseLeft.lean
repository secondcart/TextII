import Game.Topics.Bijections

World "Bijections"
Level 15
Title "単射性を使って左逆写像を得る"

Introduction "
第14問の写像を g とします。`g (f x)` は、x と同じ出力を与える入力の一つです。f が単射なら、これが必ず x 自身になるのはなぜでしょうか。
"

/-- 単射性を使って左逆写像を得る。 -/
Statement {α β : Type*} (f : α → β) (hi : Function.Injective f) (hs : Function.Surjective f) (x : α) : TextII.inverseOfSurj f hs (f x) = x := by
  Hint "単射性を使い、入力の等号を出力の等号に帰着します。"
  Hint (hidden := true) "入力例　`apply {hi}`"
  apply hi
  Hint "第14問の右逆の等式 `TextII.inverseRight` を、出力 `{f} {x}` に適用します。"
  Hint (hidden := true) "入力例　`exact TextII.inverseRight {f} {hs} ({f} {x})`"
  exact TextII.inverseRight f hs (f x)

NewTheorem TextII.inverseRight

Conclusion "
### 証明を振り返る
第14問の右逆の等式に `f x` を入れると `f (g (f x)) = f x` です。単射性から `g (f x) = x` が従います。選択公理で作った g を使いましたが、単射なら各出力に対応する入力は一つに決まります。

### 紙で考える課題

二つの値を持つ `Bool` から一つの値だけを持つ `Unit` への写像 f を考えます。全射ですが単射ではないのはなぜですか。`TextII.inverseOfSurj` がどちらの入力を選んでも、右逆にはなり、左逆にはならないことを説明しましょう。
"
