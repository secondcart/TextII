import Game.Topics.Bijections

World "Bijections"
Level 3
Title "全射の定義を読む"

Introduction "全射性は終域のすべての元に対して入力が存在する性質です。入力は出力 y に応じて選べます。"

/-- 全射の定義を読む。 -/
Statement {α β : Type*} (f : α → β) (h : ∀ y : β, ∃ x : α, f x = y) : Function.Surjective f := by
  Hint "終域の任意の元 y を取ります。"
  Hint (hidden := true) "入力例：`intro y`。変数名は画面に合わせてください。"
  intro y
  Hint "y に対応する入力の存在証明を仮定 h から取り出します。"
  Hint (hidden := true) "入力例：`exact h y`。変数名は画面に合わせてください。"
  exact h y

NewDefinition Function.Surjective

Conclusion "全射性は全称量化の後に存在量化が続く命題です。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 終域の任意の元 y を取ります。 Lean：`intro y`\n2. 得られた証明を現在の結論に適用する。 y に対応する入力の存在証明を仮定 h から取り出します。 Lean：`exact h y`"
