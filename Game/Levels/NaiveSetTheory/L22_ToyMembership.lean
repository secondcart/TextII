import Game.Topics.NaiveSetTheory

open Set

World "NaiveSetTheory"
Level 22
Title "具体例：空集合は空集合だけを含む集合に属する"

Introduction "
false を空集合、true を空集合だけを含む集合に見立てます。これは二対象の関係の例であり、ZFC のモデルではありません。
"

/-- 具体例：空集合は空集合だけを含む集合に属する。 -/
Statement : TextII.toyMem false true := by
  Hint (strict := true) "二つの等号はそれぞれ反射律です。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨rfl, rfl⟩`"
  exact ⟨rfl, rfl⟩

NewDefinition TextII.toyMem

Conclusion "
### 証明を振り返る
この二対象の模型では false が空集合、true が空集合だけを含む集合を表します。唯一成立する所属関係は前者から後者への所属です。
"
