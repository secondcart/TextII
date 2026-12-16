import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 38
Title "符号反転による加法同型"

Introduction "
符号を反転すると、もう一度反転して元に戻せます。加法と順序については各々の定義に従って保存されるかを調べてください。

Equiv と加法保存から AddEquiv を構成しました。
"

/-- 符号反転による加法同型。 -/
Statement (m n : ℤ) : TextII.negAddEquiv (m + n) = TextII.negAddEquiv m + TextII.negAddEquiv n := by
  Hint (strict := true) "加法同型の加法保存を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.negAddEquiv.map_add {m} {n}`"
  exact TextII.negAddEquiv.map_add m n

NewDefinition TextII.negAddEquiv
NewTheorem TextII.negPreservesAdd

Conclusion "
### 紙の証明
符号反転は自身を逆とする全単射であり、二つの整数の和をその像の和に送る。この二つをまとめて加法同型と見たとき、演算の保存条件を取り出せば求める等式を得る。
"
