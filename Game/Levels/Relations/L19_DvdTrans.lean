import Game.Topics.Relations

World "Relations"
Level 19
Title "整数の整除関係：推移性"

Introduction "
a が b を割り切り、b が c を割り切るとします。二つの仮定からそれぞれ倍率を取り出し、c を a の何倍と書けるか考えましょう。
"

/-- 整数の整除関係：推移性。 -/
Statement : TextII.RelTrans TextII.dvdRel := by
  Hint "推移性の定義を展開します。"
  Hint (hidden := true) "入力例　`unfold TextII.RelTrans`"
  unfold TextII.RelTrans
  Hint "三つの整数と二つの整除関係を導入します。"
  Hint (hidden := true) "入力例　`intro a b c hab hbc`"
  intro a b c hab hbc
  Hint "{b} = {a}*k を満たす k を取り出します。"
  Hint (hidden := true) "入力例　`rcases {hab} with ⟨k, hk⟩`"
  rcases hab with ⟨k, hk⟩
  Hint "{c} = {b}*l を満たす l を取り出します。"
  Hint (hidden := true) "入力例　`rcases {hbc} with ⟨l, hl⟩`"
  rcases hbc with ⟨l, hl⟩
  Hint "結論を存在命題に展開します。"
  Hint (hidden := true) "入力例　`unfold TextII.dvdRel`"
  unfold TextII.dvdRel
  Hint "{c} を表す等式の {b} を置き換えると、{a} に掛かる倍率を {k} と {l} でどう書けますか。"
  Hint (hidden := true) "入力例　`refine ⟨{k} * {l}, ?_⟩`"
  refine ⟨k * l, ?_⟩
  Hint "二つの等式を使って、左辺から順に {c}、次に {b} を置き換えましょう。"
  Hint (hidden := true) "入力例　`rw [{hl}, {hk}]`"
  rw [hl, hk]
  Hint "掛け算の括弧の位置をそろえましょう。"
  Hint (hidden := true) "入力例　`ring`"
  ring

NewTheorem TextII.dvdRelRefl

Conclusion "
### 証明を振り返る
`b = a * k` と `c = b * l` から、代入によって `c = (a * k) * l = a * (k * l)` が得られます。二つの倍率の積も整数です。割り算をしないので、a が零でも同じ議論が通ります。
"
