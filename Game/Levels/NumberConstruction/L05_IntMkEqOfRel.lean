import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 5
Title "同値関係から商型の等号"

Introduction "
第2〜4問で同値関係ができました。組が違っていても、同じ整数を表すことを Lean でどう書きますか。

`TextII.MyInt` はこの関係で組をまとめた商型です。`TextII.mkInt p` は組 `p` の同値類で、`p` をこの類の代表元と呼びます。
"

/-- 同値関係から商型の等号。 -/
Statement (p q : TextII.IntPair) (h : TextII.intRel p q) : TextII.mkInt p = TextII.mkInt q := by
  Hint "第11回で使った `Quotient.sound` に、代表元どうしの関係を渡します。"
  Hint (hidden := true) "入力例　`exact Quotient.sound {h}`"
  exact Quotient.sound h

NewDefinition TextII.MyInt TextII.intSetoid TextII.mkInt
NewTheorem TextII.intRelTrans

Conclusion "
### 証明を振り返る
同値な二つの組は一つの類に入ります。`p = q` を示さなくても、`TextII.mkInt p = TextII.mkInt q` が得られます。
"
