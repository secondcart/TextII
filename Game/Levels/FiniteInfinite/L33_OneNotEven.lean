import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 33
Title "1 は正の偶数に属さない"

Introduction "
正の自然数を 2 倍すると正の偶数が並びます。どの集合を終域に取るとこの対応が全単射になるでしょうか。

正の自然数1を反例にします。
"

/-- 1 は正の偶数に属さない。 -/
Statement : TextII.posOne ∉ TextII.positiveEvens := by
  Hint (strict := true) "1 が正の偶数だと仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "二倍する前の元と等式を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with ⟨n, hn⟩`"
  rcases h with ⟨n, hn⟩
  Hint (strict := true) "値を展開します。仮定の型を定義の中身で読み替えます。"
  Hint (hidden := true) (strict := true) "入力例　`change 1 = 2 * {n}.val at {hn}`"
  change 1 = 2 * n.val at hn
  Hint (strict := true) "自然数の二倍が1になることはありません。"
  Hint (hidden := true) (strict := true) "入力例　`omega`"
  omega

NewDefinition TextII.posOne
NewTheorem TextII.doubleToEvensBijective

Conclusion "
### 証明を振り返る
1 は正の自然数ですが、どの自然数を 2 倍しても 1 にはなりません。正の偶数の集合から漏れる具体的な元です。
"
