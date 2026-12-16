import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 9
Title "自分自身は一元集合に属する"

Introduction "
a を一点集合 {a} に送れば元を失わずに冪集合へ移せます。全射を否定する対角線論法と組み合わせて濃度を比べましょう。

ここで示すのは `a ∈ TextII.cantorSingleton a` です。
"

/-- 自分自身は一元集合に属する。 -/
Statement {α : Type*} (a : α) : a ∈ TextII.cantorSingleton a := by
  Hint (strict := true) "一元集合への所属は元の等号と同値です。"
  Hint (hidden := true) (strict := true) "入力例　`exact Set.mem_singleton_iff.mpr rfl`"
  exact Set.mem_singleton_iff.mpr rfl

NewDefinition TextII.cantorSingleton

Conclusion "
### 証明を振り返る
x を唯一の元とする集合には x が属します。この所属をもう一方の一点集合へ移すと、もとの二元を比較できます。
"
