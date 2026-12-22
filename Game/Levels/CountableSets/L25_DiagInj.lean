import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 25
Title "対角線の番号付けは単射"

Introduction "
第24問で対角線が決まったら、番号のどの部分から第一成分を読み取れるでしょうか。二つの成分を順に復元します。
"

/-- 対角線の番号付けは単射。 -/
Statement : Function.Injective TextII.diagCode := by
  Hint "二つの組の番号が等しいと仮定します。"
  Hint (hidden := true) "入力例　`intro p q h`"
  intro p q h
  Hint "第一の組を分解します。"
  Hint (hidden := true) "入力例　`rcases {p} with ⟨a, b⟩`"
  rcases p with ⟨a, b⟩
  Hint "第二の組を分解します。"
  Hint (hidden := true) "入力例　`rcases {q} with ⟨c, d⟩`"
  rcases q with ⟨c, d⟩
  Hint (strict := true) "等しい番号は同じ対角線に属します。"
  Hint (hidden := true) (strict := true) "入力例　`have hs := TextII.diagSame {a} {b} {c} {d} {h}`"
  have hs := TextII.diagSame a b c d h
  Hint "番号の定義を展開します。"
  Hint (hidden := true) "入力例　`simp only [TextII.diagCode] at {h}`"
  simp only [TextII.diagCode] at h
  Hint "三角数の部分を共通にします。"
  Hint (hidden := true) "入力例　`rw [{hs}] at {h}`"
  rw [hs] at h
  Hint (strict := true) "第一成分が一致します。"
  Hint (hidden := true) (strict := true) "入力例　`have ha : {a} = {c} := by omega`"
  have ha : a = c := by omega
  Hint (strict := true) "和の一致から第二成分も一致します。"
  Hint (hidden := true) (strict := true) "入力例　`have hb : {b} = {d} := by omega`"
  have hb : b = d := by omega
  Hint "二成分の等号をそれぞれ左辺に適用すれば、両辺は同じ組になります。"
  Hint (hidden := true) "入力例　`rw [{ha}, {hb}]`"
  rw [ha, hb]

NewTheorem TextII.diagSame

Conclusion "
### 証明を振り返る
開始番号が共通なので、それを両辺から消すと第一成分が一致します。成分の和も等しいので第二成分も一致し、二つの組は同じです。
"
