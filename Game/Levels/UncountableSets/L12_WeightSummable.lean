import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 12
Title "重みの級数も収束する"

Introduction "重みの級数も収束する。\n\nこの問題の最初の方針：得られた証明を現在の結論に適用する。まず表示ヒントを参考に考え、入力が分からなければ Next hint を開きましょう。"

/-- 重みの級数も収束する。 -/
Statement : Summable TextII.weight := by
  Hint "公比1/3の幾何級数の各項に2/3を掛けたものです。"
  Hint (hidden := true) "入力例：`exact Summable.mul_left (2 / 3 : ℝ) TextII.geoSummable`。変数名は画面に合わせてください。"
  exact Summable.mul_left (2 / 3 : ℝ) TextII.geoSummable

NewDefinition TextII.weight
NewTheorem Summable.mul_left TextII.geoSummable

Conclusion "証明完了。次の問題でも今回の考え方を利用します。\n\n### 証明の流れとLeanの対応\n1. 得られた証明を現在の結論に適用する。 公比1/3の幾何級数の各項に2/3を掛けたものです。 Lean：`exact Summable.mul_left (2 / 3 : ℝ) TextII.geoSummable`"
