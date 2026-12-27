import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 31
Title "自然数のモデルで 0 の空性を確かめる"

Introduction "
第7問の表で見た所属と大小の対応を、Lean の `ℕ` で試しましょう。`TextII.natMem m n` を `m < n` と定めると、0 に入る自然数はあるでしょうか。
"

/-- 自然数のモデルで 0 の空性を確かめる。 -/
Statement : TextII.EmptySpec TextII.natMem 0 := by
  Hint "空性の定義を開き、0 に入ると仮定した対象を取ります。"
  Hint (hidden := true) "入力例　`intro x hx`"
  intro x hx
  Hint "`TextII.natMem` の定義に従って所属の仮定を不等式に直します。"
  Hint (hidden := true) "入力例　`change {x} < 0 at {hx}`"
  change x < 0 at hx
  Hint "自然数の下限と両立しない不等式です。`omega` で矛盾を示せます。"
  Hint (hidden := true) "入力例　`omega`"
  omega

NewDefinition TextII.natMem
NewTheorem TextII.natEmpty
DisabledTheorem TextII.natEmpty

Conclusion "
### 証明を振り返る
`TextII.natMem x 0` は `x < 0` を意味します。これを満たす自然数はないため、0 はこのモデルで `TextII.EmptySpec` を満たします。
"
