import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 16
Title "単射性"

Introduction "
congrArg は部分型の値を比較し、Subtype.ext は値の等号から部分型の等号を作ります。
"

/-- 単射性。 -/
Statement : Function.Injective TextII.parityMap := by
  Hint (strict := true) "二つの入力と出力の等号を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro p q h`"
  intro p q h
  Hint (strict := true) "出力の部分型から自然数の値の等号を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`have hv := congrArg (fun k : TextII.PosNat => k.val) {h}`"
  have hv := congrArg (fun k : TextII.PosNat => k.val) h
  Hint (strict := true) "算術的な補助定理を使います。途中で使う `↑{p}.1 = ↑{q}.1 ∧ {p}.2 = {q}.2` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have he := TextII.parityValueInj {p}.1.val {q}.1.val {p}.1.property {q}.1.property {p}.2 {q}.2 {hv}`"
  have he := TextII.parityValueInj p.1.val q.1.val p.1.property q.1.property p.2 q.2 hv
  Hint (strict := true) "部分型の等号とビットの等号から順序対の等号を作ります。"
  Hint (hidden := true) (strict := true) "入力例　`exact Prod.ext (Subtype.ext {he}.1) {he}.2`"
  exact Prod.ext (Subtype.ext he.1) he.2

NewTheorem TextII.parityValueInj

Conclusion "
### 紙の証明
出力が同じなら、その自然数としての値が等しい。番号の一意性より第一成分の自然数と第二成分のビットがそれぞれ一致する。正値の証明を区別する必要はないので、もとの組は等しい。
"
