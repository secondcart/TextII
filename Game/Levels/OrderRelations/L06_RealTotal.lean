import Game.Topics.OrderRelations

World "OrderRelations"
Level 6
Title "実数の比較可能性"

Introduction "全順序は半順序に比較可能性を加えたものです。IsTotalRel は比較可能性だけを表します。"

/-- 実数の比較可能性。表示された命題を証明してください。 -/
Statement : TextII.IsTotalRel (fun a b : ℝ => a ≤ b) := by
  Hint "任意の実数を二つ取ります。"
  Hint (hidden := true) "入力例：`intro a b`。変数名は画面に合わせてください。"
  intro a b
  Hint "通常の実数の順序では少なくとも一方向に大小関係があります。"
  Hint (hidden := true) "入力例：`exact le_total a b`。変数名は画面に合わせてください。"
  exact le_total a b

NewDefinition TextII.IsTotalRel
NewTheorem le_total TextII.dvdPartial

Conclusion "後でこの選言を場合分けします。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 任意の実数を二つ取ります。 Lean：`intro a b`\n2. 得られた証明を現在の結論に適用する。 通常の実数の順序では少なくとも一方向に大小関係があります。 Lean：`exact le_total a b`"
