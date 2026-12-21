import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 30
Title "像への写像は代表元によらない"

Introduction "
同じ類の二元を第29問の写像で送ります。像への所属を示した証明が違っても、部分型の元として等しいと示すにはどこを比べればよいでしょうか。
"

/-- 像への写像は代表元によらない。 -/
Statement {α β : Type*} (f : α → β) (a b : α) (h : (TextII.fiberSetoid f).r a b) : TextII.toRange f a = TextII.toRange f b := by
  Hint "`Subtype.ext` で値の等号に帰着します。"
  Hint (hidden := true) "入力例　`apply Subtype.ext`"
  apply Subtype.ext
  Hint "{h} は定義上、必要な値の等号です。"
  Hint (hidden := true) "入力例　`exact {h}`"
  exact h

Conclusion "
### 証明を振り返る
同値な二元の出力は定義により等しくなります。像への所属の証明が違っても、値が一致すれば像の元として同じです。
"
