import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 9
Title "代表元自身は同値類に属する"

Introduction "h : Equivalence R は三つの性質をまとめた証明です。h.refl で反射性を取り出します。"

/-- 代表元自身は同値類に属する。表示された命題を証明してください。 -/
Statement {α : Type*} {R : α → α → Prop} (h : Equivalence R) (a : α) : a ∈ TextII.eqClass R a := by
  Hint "同値類への所属を関係に翻訳します。"
  Hint (hidden := true) "入力例：`change R a a`。変数名は画面に合わせてください。"
  change R a a
  Hint "h の反射性を a に適用します。"
  Hint (hidden := true) "入力例：`exact h.refl a`。変数名は画面に合わせてください。"
  exact h.refl a


Conclusion "同値類は必ず空でありません。\n\n### 証明の流れとLeanの対応\n1. 定義上等しい具体的な式に読み替える。 同値類への所属を関係に翻訳します。 Lean：`change R a a`\n2. 得られた証明を現在の結論に適用する。 h の反射性を a に適用します。 Lean：`exact h.refl a`"
