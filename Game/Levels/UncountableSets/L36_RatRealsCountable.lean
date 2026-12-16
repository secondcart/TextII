import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 36
Title "実数内の有理数全体は可算"

Introduction "実数内の有理数全体は可算。\n\nこの問題の最初の方針：ゴールの形を確認する。まず表示ヒントを参考に考え、入力が分からなければ Next hint を開きましょう。"

/-- 実数内の有理数全体は可算。 -/
Statement : TextII.rationalReals.Countable := by
  Hint "第19ワールドの有理数の可算性を型クラスとして導入します。"
  Hint (hidden := true) "入力例：`letI : Countable ℚ := TextII.rationalsCountable`。変数名は画面に合わせてください。"
  letI : Countable ℚ := TextII.rationalsCountable
  Hint "可算型からの写像の像は可算です。"
  Hint (hidden := true) "入力例：`exact TextII.countableRange (fun q : ℚ => (q : ℝ))`。変数名は画面に合わせてください。"
  exact TextII.countableRange (fun q : ℚ => (q : ℝ))

NewDefinition TextII.rationalReals

Conclusion "証明完了。次の問題でも今回の考え方を利用します。\n\n### 証明の流れとLeanの対応\n1. 現在のゴールに対応する証明操作を行う。 第19ワールドの有理数の可算性を型クラスとして導入します。 Lean：`letI : Countable ℚ := TextII.rationalsCountable`\n2. 得られた証明を現在の結論に適用する。 可算型からの写像の像は可算です。 Lean：`exact TextII.countableRange (fun q : ℚ => (q : ℝ))`"
