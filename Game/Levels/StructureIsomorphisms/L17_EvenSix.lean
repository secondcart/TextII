import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 17
Title "部分型の元を構成する"

Introduction "部分型の元を構成する。定義と既習の定理を一つずつ使いましょう。"

/-- 部分型の元を構成する。 -/
Statement : Nonempty TextII.EvenInt := by
  Hint "値6とその性質を含む部分型の元を証人とします。"
  Hint (hidden := true) "入力例：`refine ⟨⟨6, ?_⟩⟩`。変数名は画面に合わせてください。"
  refine ⟨⟨6, ?_⟩⟩
  Hint "6は2の3倍なので、証人3を指定します。"
  Hint (hidden := true) "入力例：`refine ⟨3, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨3, ?_⟩
  Hint "数値を計算します。"
  Hint (hidden := true) "入力例：`norm_num`。変数名は画面に合わせてください。"
  norm_num

NewDefinition TextII.EvenInt
NewTheorem TextII.inverseMonotone

Conclusion "この問題をクリアしました。次の問題へ進みましょう。\n\n### 証明の流れとLeanの対応\n1. 現在のゴールに対応する証明操作を行う。 値6とその性質を含む部分型の元を証人とします。 Lean：`refine ⟨⟨6, ?_⟩⟩`\n2. 現在のゴールに対応する証明操作を行う。 6は2の3倍なので、証人3を指定します。 Lean：`refine ⟨3, ?_⟩`\n3. 具体的な数値を計算する。 数値を計算します。 Lean：`norm_num`"
