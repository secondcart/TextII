import Game.Topics.Quantifiers

World "Quantifiers"
Level 10
Title "全称量化どうしの交換"

Introduction "
対象の範囲が互いに依存しない場合、同じ種類の量化記号は交換できます。P の引数順は変えません。
"

/-- 全称量化どうしの交換。表示された命題を証明してください。 -/
Statement {α β : Type*} (P : α → β → Prop) : (∀ x : α, ∀ y : β, P x y) ↔ (∀ y : β, ∀ x : α, P x y) := by
  Hint "結論を構成する条件を個別に示す。"
  Hint (hidden := true) "`constructor` で2方向に分けます。"
  constructor
  Hint "順方向です。 で仮定と新しい順序の変数を導入します。"
  Hint (hidden := true) "順方向です。`intro h y x` で仮定と新しい順序の変数を導入します。"
  intro h y x
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "元の順序で仮定を適用します。`exact {h} {x} {y}`。"
  exact h x y
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "逆方向です。`intro h x y`。"
  intro h x y
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "仮定の順序に合わせて `exact {h} {y} {x}`。"
  exact h y x

Conclusion "
量化の順番と P に引数を渡す順番を区別しましょう。
"
