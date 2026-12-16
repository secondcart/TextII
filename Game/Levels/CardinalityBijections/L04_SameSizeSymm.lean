import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 4
Title "命題18.2：対称性"

Introduction "全単射の逆写像も全単射です。"

/-- 命題18.2：対称性。 -/
Statement {α β : Type*} (h : TextII.SameSize α β) : TextII.SameSize β α := by
  Hint "全単射 e を取り出します。"
  Hint (hidden := true) "入力例：`rcases h with ⟨e⟩`。変数名は画面に合わせてください。"
  rcases h with ⟨e⟩
  Hint "逆向きの全単射を証人として選びます。"
  Hint (hidden := true) "入力例：`exact ⟨e.symm⟩`。変数名は画面に合わせてください。"
  exact ⟨e.symm⟩

NewTheorem TextII.sameSizeRefl

Conclusion "ここで証明した内容を次の問題でも利用します。\n\n### 証明の流れとLeanの対応\n1. 仮定を分解し、必要な証人や条件を取り出す。 全単射 e を取り出します。 Lean：`rcases h with ⟨e⟩`\n2. 得られた証明を現在の結論に適用する。 逆向きの全単射を証人として選びます。 Lean：`exact ⟨e.symm⟩`"
