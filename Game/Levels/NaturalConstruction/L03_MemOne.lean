import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 3
Title "1 の唯一の元は0"

Introduction "0 は空集合、1 は空集合を唯一の元として持つ集合です。存在を仮定した z と s を使って所属条件を証明します。"

/-- 1 の唯一の元は0。 -/
Statement {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (hz : TextII.EmptySpec E z) (hs : TextII.SuccMapSpec E s) (x : U) : E x (TextII.oneOf z s) ↔ x = z := by
  Hint "1 の定義を展開します。"
  change E x (s z) ↔ x = z
  Hint "後者の所属条件を使います。"
  rw [hs z x]
  Hint "0 は元を持ちません。"
  have hn : ¬ E x z := hz x
  Hint "偽との選言を簡約します。"
  simp [hn]

NewDefinition TextII.oneOf
NewTheorem TextII.memSuccOfMem

Conclusion "1 の唯一の元は0を証明できました。"
