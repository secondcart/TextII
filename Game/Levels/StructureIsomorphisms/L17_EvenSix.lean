import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 17
Title "部分型の元を構成する"

Introduction "部分型の元を構成する。定義と既習の定理を一つずつ使いましょう。"

/-- 部分型の元を構成する。 -/
Statement : Nonempty TextII.EvenInt := by
  Hint "値6とその性質を含む部分型の元を証人とします。"
  refine ⟨⟨6, ?_⟩⟩
  Hint "6は2の3倍なので、証人3を指定します。"
  refine ⟨3, ?_⟩
  Hint "数値を計算します。"
  norm_num

NewDefinition TextII.EvenInt
NewTheorem TextII.inverseMonotone

Conclusion "この問題をクリアしました。次の問題へ進みましょう。"
