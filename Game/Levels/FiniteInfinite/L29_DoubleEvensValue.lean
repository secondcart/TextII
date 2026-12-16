import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 29
Title "終域を正の偶数全体に変更する"

Introduction "positiveEvens は正の自然数の部分集合です。doubleToEvens n の値は二重の部分型になっています。"

/-- 終域を正の偶数全体に変更する。 -/
Statement (n : TextII.PosNat) : (TextII.doubleToEvens n).val.val = 2 * n.val := by
  Hint "二重の部分型の値を展開します。"
  Hint (hidden := true) "入力例：`rfl`。変数名は画面に合わせてください。"
  rfl

NewDefinition TextII.positiveEvens TextII.doubleToEvens

Conclusion "元の自然数を取り出すには val を二回使います。\n\n### 証明の流れとLeanの対応\n1. 両辺が定義上等しいことを確認する。 二重の部分型の値を展開します。 Lean：`rfl`"
