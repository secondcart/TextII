import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 33
Title "正の偶数から漏れる元を探す"

Introduction "
第32問では、終域を正の偶数に絞りました。正の自然数全体に戻すと、そこから漏れる元を一つ挙げられますか。`TextII.PosNat` の元は、自然数と正である証明の組です。
"

/-- 正の偶数から漏れる元を探す。 -/
Statement : ∃ x : TextII.PosNat, x ∉ TextII.positiveEvens := by
  Hint "正の偶数から漏れる数を選び、正であることの証明と組にして渡しましょう。"
  Hint (hidden := true) "入力例　`refine ⟨⟨1, by decide⟩, ?_⟩`"
  refine ⟨⟨1, by decide⟩, ?_⟩
  Hint "選んだ数が正の偶数に含まれると仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "正の偶数の定義から、倍にする前の数と等式を取り出しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with ⟨n, hn⟩`"
  rcases h with ⟨n, hn⟩
  Hint "等式の左辺を、選んだ数の自然数としての値に直しましょう。"
  Hint (hidden := true) "入力例　`change 1 = 2 * {n}.val at {hn}`"
  change 1 = 2 * n.val at hn
  Hint "その等式は自然数の範囲で成り立ちますか。"
  Hint (hidden := true) "入力例　`omega`"
  omega

NewTheorem TextII.doubleToEvensBijective

Conclusion "
### 証明を振り返る
例えば 1 は正の自然数です。これが正の偶数なら `1 = 2 * n.val` となりますが、自然数を 2 倍して 1 にはできません。ほかの正の奇数を選んでも同じ結論が得られます。
"
