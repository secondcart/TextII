import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 16
Title "奇数と偶数への振り分けは単射"

Introduction "
第15問の結論は自然数とビットの等号でした。これを `TextII.PosNat × Bool` の組の等号に戻すには、どの段階で部分型の外延性を使えばよいでしょうか。
"

/-- 奇数と偶数への振り分けは単射。 -/
Statement : Function.Injective TextII.parityMap := by
  Hint "二つの組を取り、その像が等しいと仮定します。"
  Hint (hidden := true) "入力例　`intro p q h`"
  intro p q h
  Hint (strict := true) "両辺に `Subtype.val` を適用して、番号の値を比べます。"
  Hint (hidden := true) (strict := true) "入力例　`have hv := congrArg Subtype.val {h}`"
  have hv := congrArg Subtype.val h
  Hint (strict := true) "両方の正値性と今得た等式を第15問に渡します。"
  Hint (hidden := true) (strict := true) "入力例　`have he := TextII.parityValueInj {p}.1.val {q}.1.val {p}.1.property {q}.1.property {p}.2 {q}.2 {hv}`"
  have he := TextII.parityValueInj p.1.val q.1.val p.1.property q.1.property p.2 q.2 hv
  Hint "自然数の一致を部分型の一致に戻してから、二成分の一致を組の等号にまとめます。"
  Hint (hidden := true) "入力例　`exact Prod.ext (Subtype.ext {he}.1) {he}.2`"
  exact Prod.ext (Subtype.ext he.1) he.2

NewTheorem TextII.parityValueInj

Conclusion "
### 紙の証明
出力の等号から自然数としての値が等しいと分かります。第15問により入力の自然数とビットがそれぞれ一致します。正の自然数の部分型は値が等しければ等しいので、二つの入力の組は一致します。
"
