import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 31
Title "正の偶数への写像は全射"

Introduction "
正の偶数の定義から証人を選び、二重の部分型の等号を二回 Subtype.ext で展開します。
"

/-- 正の偶数への写像は全射。 -/
Statement : Function.Surjective TextII.doubleToEvens := by
  Hint (strict := true) "任意の正の偶数 y を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro y`"
  intro y
  Hint (strict := true) "所属証明から二倍する前の正の自然数を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {y}.property with ⟨n, hn⟩`"
  rcases y.property with ⟨n, hn⟩
  Hint (strict := true) "{n} を証人に選びます。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨{n}, ?_⟩`"
  refine ⟨n, ?_⟩
  Hint (strict := true) "正の偶数としての等号を正の自然数の等号に帰着します。"
  Hint (hidden := true) (strict := true) "入力例　`apply Subtype.ext`"
  apply Subtype.ext
  Hint (strict := true) "正の自然数としての等号を自然数の等号に帰着します。"
  Hint (hidden := true) (strict := true) "入力例　`apply Subtype.ext`"
  apply Subtype.ext
  Hint (strict := true) "目標は `↑↑(TextII.doubleToEvens {n}) = ↑↑{y}` です。{hn} の向きを逆にします。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hn}.symm`"
  exact hn.symm

NewTheorem TextII.doubleEvensInjective

Conclusion "
### 証明を振り返る
正の偶数は 2n と書けます。もとの数が正なので半分の n も正であり、定義域の中に原像が見つかります。
"
