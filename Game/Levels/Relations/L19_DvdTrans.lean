import Game.Topics.Relations

World "Relations"
Level 19
Title "整数の整除関係：推移性"

Introduction "
b = a*k, c = b*l なら c = a*(k*l) です。証人の積を選ぶことが重要です。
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
  Hint "新しい証人 {k}*{l} を選びます。"
  Hint (hidden := true) "入力例　`refine ⟨{k} * {l}, ?_⟩`"
  refine ⟨k * l, ?_⟩
  Hint "{c} を {b}*{l} に、{b} を {a}*{k} に書き換えます。"
  Hint (hidden := true) "入力例　`rw [{hl}, {hk}]`"
  rw [hl, hk]
  Hint "積の結合に対応する等式を証明します。"
  Hint (hidden := true) "入力例　`ring`"
  ring

NewTheorem TextII.dvdRelRefl

Conclusion "
### 証明を振り返る
b = am、c = bn と書くと c = a(mn) です。二つの商の積が、両端の整除関係を示す新しい商になります。
"
