import Game.Topics.Relations

World "Relations"
Level 11
Title "等号の推移性"

Introduction "
RelTrans R は R a b と R b c から R a c を導けることです。等号の場合は a=b, b=c をつなぎます。hab.trans hbc や calc でも書けますが、ゲームでは既習の rw を使います。
"

/-- 等号の推移性。 -/
Statement {α : Type*} : TextII.RelTrans (fun a b : α => a = b) := by
  Hint (strict := true) "推移性の定義を展開します。"
  Hint (hidden := true) (strict := true) "入力例　`unfold TextII.RelTrans`"
  unfold TextII.RelTrans
  Hint (strict := true) "三つの対象と二つの等号を導入します。"
  Hint (hidden := true) (strict := true) "入力例　`intro a b c hab hbc`"
  intro a b c hab hbc
  Hint (strict := true) "{a} を {b} に書き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`rw [{hab}]`"
  rw [hab]
  Hint (strict := true) "残った {b} = {c} は仮定 {hbc} です。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hbc}`"
  exact hbc

NewDefinition TextII.RelTrans

Conclusion "
### 証明を振り返る
a = b と b = c があれば、中間の b を通して a = c が得られます。推移性はこの二つの等式をつなぐ性質です。
"
