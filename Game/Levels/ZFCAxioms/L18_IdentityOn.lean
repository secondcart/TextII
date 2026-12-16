import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 18
Title "置換の準備：各入力で一意に定まる"

Introduction "置換の準備：各入力で一意に定まる。どの仮定が必要かを確認しながら証明しましょう。"

/-- 置換の準備：各入力で一意に定まる。 -/
Statement {U : Type*} (E : U → U → Prop) (A : U) : ∀ x : U, E x A → ∃! y : U, y = x := by
  Hint "A の任意の元を取ります。"
  Hint (hidden := true) "入力例：`intro x hx`。変数名は画面に合わせてください。"
  intro x hx
  Hint "各入力について恒等対応の一意存在が成立します。"
  Hint (hidden := true) "入力例：`exact TextII.identityUnique x`。変数名は画面に合わせてください。"
  exact TextII.identityUnique x

NewTheorem TextII.identityUnique

Conclusion "置換の準備：各入力で一意に定まるを証明できました。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 A の任意の元を取ります。 Lean：`intro x hx`\n2. 得られた証明を現在の結論に適用する。 各入力について恒等対応の一意存在が成立します。 Lean：`exact TextII.identityUnique x`"
