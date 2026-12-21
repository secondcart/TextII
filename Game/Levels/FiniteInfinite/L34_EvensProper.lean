import Game.Doc.Support
import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 34
Title "正の偶数全体は真部分集合"

Introduction "
第33問で見つけた元を使って、正の偶数全体と `Set.univ` を区別しましょう。二つの集合が等しければ、その元はどちらに属するでしょうか。
"

/-- 正の偶数全体は真部分集合。 -/
Statement : TextII.positiveEvens ≠ Set.univ := by
  Hint "正の偶数全体と全体集合が一致すると仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "第33問で見つけた元と、その元が正の偶数に含まれない証明を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases TextII.existsNonEven with ⟨x, hx⟩`"
  rcases TextII.existsNonEven with ⟨x, hx⟩
  Hint "その元が正の偶数に属すれば、どの仮定と矛盾しますか。"
  Hint (hidden := true) "入力例　`apply {hx}`"
  apply hx
  Hint "仮定の等式で、所属先を全体集合に書き換えます。"
  Hint (hidden := true) "入力例　`rw [{h}]`"
  rw [h]
  Hint "`{x} ∈ Set.univ` は、どの元についても成り立ちます。"
  Hint (hidden := true) "入力例　`exact Set.mem_univ {x}`"
  exact Set.mem_univ x

NewDefinition TextII.posOne
NewTheorem TextII.existsNonEven Set.mem_univ

Conclusion "
### 証明を振り返る
第33問の元は全体集合に属し、正の偶数全体には属しません。この違いだけで二つの集合を区別できるので、どの反例を選んだかは使いません。例に挙げた 1 は、正の自然数の型では `TextII.posOne` とも書けます。
"
