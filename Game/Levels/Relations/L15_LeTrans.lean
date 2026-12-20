import Game.Topics.Relations

World "Relations"
Level 15
Title "自然数の順序：推移性"

Introduction "
第11問では二つの等号をつなぎました。不等式でも、中間の数がどちらの辺に現れているかに注目してみましょう。
"

/-- 自然数の順序：推移性。 -/
Statement : TextII.RelTrans TextII.leRel := by
  Hint "推移性の定義を展開します。"
  Hint (hidden := true) "入力例　`unfold TextII.RelTrans`"
  unfold TextII.RelTrans
  Hint "三つの対象と二つの関係を導入します。"
  Hint (hidden := true) "入力例　`intro a b c hab hbc`"
  intro a b c hab hbc
  Hint "不等号の推移律でつなぎます。"
  Hint (hidden := true) "入力例　`exact le_trans {hab} {hbc}`"
  exact le_trans hab hbc

NewTheorem le_trans

Conclusion "
### 証明を振り返る
`a ≤ b` と `b ≤ c` をつなぐと `a ≤ c` が従います。自然数の `≤` は反射性・反対称性・推移性を満たし、対称性は満たしません。

### 紙で考える課題
集合 `{1, 2, 3}` 上で `a ≤ b` を満たす順序対 `(a, b)` をすべて書き出してください。反射性・対称性・反対称性・推移性をそれぞれ満たすか、理由を添えて表にしましょう。
"
