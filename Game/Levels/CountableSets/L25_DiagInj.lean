import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 25
Title "対角線の番号付けは単射"

Introduction "
組 (a,b) を a+b が同じ対角線にまとめます。その行の先頭番号は T(a+b)、行内の位置は a です。

途中で `a + b = c + d` が分かると、どの条件に使えるでしょうか。
"

/-- 対角線の番号付けは単射。 -/
Statement : Function.Injective TextII.diagCode := by
  Hint (strict := true) "二つの組の番号が等しいと仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro p q h`"
  intro p q h
  Hint (strict := true) "第一の組を分解します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {p} with ⟨a, b⟩`"
  rcases p with ⟨a, b⟩
  Hint (strict := true) "第二の組を分解します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {q} with ⟨c, d⟩`"
  rcases q with ⟨c, d⟩
  Hint (strict := true) "等しい番号は同じ対角線に属します。途中で使う `{a} + {b} = {c} + {d}` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hs := TextII.diagSame {a} {b} {c} {d} {h}`"
  have hs := TextII.diagSame a b c d h
  Hint (strict := true) "番号の定義を展開します。"
  Hint (hidden := true) (strict := true) "入力例　`simp only [TextII.diagCode] at {h}`"
  simp only [TextII.diagCode] at h
  Hint (strict := true) "三角数の部分を共通にします。"
  Hint (hidden := true) (strict := true) "入力例　`rw [{hs}] at {h}`"
  rw [hs] at h
  Hint (strict := true) "第一成分が一致します。途中で使う `{a} = {c}` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have ha : {a} = {c} := by omega`"
  have ha : a = c := by omega
  Hint (strict := true) "和の一致から第二成分も一致します。途中で使う `{b} = {d}` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hb : {b} = {d} := by omega`"
  have hb : b = d := by omega
  Hint (strict := true) "二成分の等号をそれぞれ左辺に適用すれば、両辺は同じ組になります。"
  Hint (hidden := true) (strict := true) "入力例　`rw [{ha}, {hb}]`"
  rw [ha, hb]

NewTheorem TextII.diagSame

Conclusion "
### 証明を振り返る
成分の和が同じなら開始番号も同じです。番号から開始番号を引けば第一成分が決まり、和から第二成分も復元できます。
"
