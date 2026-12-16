import Game.Topics.Bijections

World "Bijections"
Level 15
Title "単射性を使って左逆写像を得る"

Introduction "
`g (f x) = x` は入力を取り戻す条件、`f (g y) = y` は目的の出力を実現する条件です。どちらから使えるか考えてみましょう。

全射性で選んだ入力が元の入力と一致することを、単射性を使って示します。
"

/-- 単射性を使って左逆写像を得る。 -/
Statement {α β : Type*} (f : α → β) (hi : Function.Injective f) (hs : Function.Surjective f) (x : α) : TextII.inverseOfSurj f hs (f x) = x := by
  Hint (strict := true) "単射性を使い、入力の等号を出力の等号に帰着します。"
  Hint (hidden := true) (strict := true) "入力例　`apply {hi}`"
  apply hi
  Hint (strict := true) "前問の右逆の等式を出力 {f} {x} に適用します。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.inverseRight {f} {hs} ({f} {x})`"
  exact TextII.inverseRight f hs (f x)

NewTheorem TextII.inverseRight

Conclusion "
### 証明を振り返る
f (g (f x)) = f x が右逆性から従います。f が単射なら外側の f を消せるので、g (f x) = x も得られます。
"
