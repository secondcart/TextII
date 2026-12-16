import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 17
Title "置換の準備：恒等対応の一意存在"

Introduction "置換の準備：恒等対応の一意存在。どの仮定が必要かを確認しながら証明しましょう。"

/-- 置換の準備：恒等対応の一意存在。 -/
Statement {U : Type*} (x : U) : ∃! y : U, y = x := by
  Hint "証人 x と条件の証明を与え、一意性を残します。"
  Hint (hidden := true) "入力例：`refine ⟨x, rfl, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨x, rfl, ?_⟩
  Hint "条件を満たす別の対象を取ります。"
  Hint (hidden := true) "入力例：`intro y hy`。変数名は画面に合わせてください。"
  intro y hy
  Hint "y = x が仮定にあります。"
  Hint (hidden := true) "入力例：`exact hy`。変数名は画面に合わせてください。"
  exact hy


Conclusion "置換の準備：恒等対応の一意存在を証明できました。\n\n### 証明の流れとLeanの対応\n1. 現在のゴールに対応する証明操作を行う。 証人 x と条件の証明を与え、一意性を残します。 Lean：`refine ⟨x, rfl, ?_⟩`\n2. 仮定を置くか、任意の対象を固定する。 条件を満たす別の対象を取ります。 Lean：`intro y hy`\n3. 得られた証明を現在の結論に適用する。 y = x が仮定にあります。 Lean：`exact hy`"
