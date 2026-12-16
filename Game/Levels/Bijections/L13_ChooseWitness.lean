import Game.Topics.Bijections

World "Bijections"
Level 13
Title "存在証明から証人を選ぶ"

Introduction "Classical.choose h は存在証明 h から対象を選びます。選んだ対象の性質は Classical.choose_spec h で得ます。選択は一般に計算アルゴリズムを与えません。"

/-- 存在証明から証人を選ぶ。 -/
Statement {α : Type*} (P : α → Prop) (h : ∃ x, P x) : P (Classical.choose h) := by
  Hint "Classical.choose_spec は、選んだ証人が元の条件を満たすという証明です。"
  Hint (hidden := true) "入力例：`exact Classical.choose_spec h`。変数名は画面に合わせてください。"
  exact Classical.choose_spec h

NewTheorem Classical.choose_spec

Conclusion "次は全射性を使って逆向きの写像を定義します。\n\n### 証明の流れとLeanの対応\n1. 得られた証明を現在の結論に適用する。 Classical.choose_spec は、選んだ証人が元の条件を満たすという証明です。 Lean：`exact Classical.choose_spec h`"
