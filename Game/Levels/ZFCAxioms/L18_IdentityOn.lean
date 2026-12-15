import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 18
Title "置換の準備：各入力で一意に定まる"

Introduction "置換の準備：各入力で一意に定まる。どの仮定が必要かを確認しながら証明しましょう。"

/-- 置換の準備：各入力で一意に定まる。 -/
Statement {U : Type*} (E : U → U → Prop) (A : U) : ∀ x : U, E x A → ∃! y : U, y = x := by
  Hint "A の任意の元を取ります。"
  intro x hx
  Hint "各入力について恒等対応の一意存在が成立します。"
  exact TextII.identityUnique x

NewTheorem TextII.identityUnique

Conclusion "置換の準備：各入力で一意に定まるを証明できました。"
