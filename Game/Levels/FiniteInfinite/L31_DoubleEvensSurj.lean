import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 31
Title "正の偶数への写像は全射"

Introduction "
第30問では同じ出力の原像が高々一つだと分かりました。正の偶数 y の所属条件 `y.property` を開くと、少なくとも一つあることも分かりますか。
"

/-- 正の偶数への写像は全射。 -/
Statement : Function.Surjective TextII.doubleToEvens := by
  Hint "任意の正の偶数 y を取ります。"
  Hint (hidden := true) "入力例　`intro y`"
  intro y
  Hint (strict := true) "所属証明から二倍する前の正の自然数を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {y}.property with ⟨n, hn⟩`"
  rcases y.property with ⟨n, hn⟩
  Hint "いま得た等式に登場するどの数を 2 倍すればよいでしょうか。"
  Hint (hidden := true) "入力例　`refine ⟨{n}, ?_⟩`"
  refine ⟨n, ?_⟩
  Hint "正の偶数としての等号を正の自然数の等号に帰着します。"
  Hint (hidden := true) "入力例　`apply Subtype.ext`"
  apply Subtype.ext
  Hint "正の自然数としての等号を自然数の等号に帰着します。"
  Hint (hidden := true) "入力例　`apply Subtype.ext`"
  apply Subtype.ext
  Hint "目標は `↑↑(TextII.doubleToEvens {n}) = ↑↑{y}` です。{hn} の向きを逆にします。"
  Hint (hidden := true) "入力例　`exact {hn}.symm`"
  exact hn.symm

NewTheorem TextII.doubleEvensInjective

Conclusion "
### 証明を振り返る
正の偶数は 2n と書けます。もとの数が正なので半分の n も正であり、定義域の中に原像が見つかります。
"
