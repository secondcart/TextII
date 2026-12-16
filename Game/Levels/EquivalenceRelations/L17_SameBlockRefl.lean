import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 17
Title "分割から作る関係：反射性"

Introduction "sameBlock P a b は a と b が同じブロックに属することです。全体を覆う条件から a を含むブロックを選べます。"

/-- 分割から作る関係：反射性。表示された命題を証明してください。 -/
Statement {α : Type*} {P : Set (Set α)} (hP : TextII.IsPartition P) : TextII.RelRefl (TextII.sameBlock P) := by
  Hint "任意の元 a を取ります。"
  Hint (hidden := true) "入力例：`intro a`。変数名は画面に合わせてください。"
  intro a
  Hint "全体を覆う条件から a を含むブロック S を取り出します。"
  Hint (hidden := true) "入力例：`rcases hP.2.2 a with ⟨S, hS, ha⟩`。変数名は画面に合わせてください。"
  rcases hP.2.2 a with ⟨S, hS, ha⟩
  Hint "a と a が同じブロックに属することを示します。"
  Hint (hidden := true) "入力例：`exact ⟨S, hS, ha, ha⟩`。変数名は画面に合わせてください。"
  exact ⟨S, hS, ha, ha⟩

NewDefinition TextII.sameBlock

NewTheorem TextII.classesPartition

Conclusion "分割から作った関係は反射的です。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 任意の元 a を取ります。 Lean：`intro a`\n2. 仮定を分解し、必要な証人や条件を取り出す。 全体を覆う条件から a を含むブロック S を取り出します。 Lean：`rcases hP.2.2 a with ⟨S, hS, ha⟩`\n3. 得られた証明を現在の結論に適用する。 a と a が同じブロックに属することを示します。 Lean：`exact ⟨S, hS, ha, ha⟩`"
