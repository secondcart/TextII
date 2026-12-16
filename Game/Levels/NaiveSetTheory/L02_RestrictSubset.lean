import Game.Topics.NaiveSetTheory

open Set

World "NaiveSetTheory"
Level 2
Title "限定して作った集合は元の集合の部分集合"

Introduction "
まず調べる範囲 A があり、その中で条件 P を満たす元を集めます。元が入らない理由として、A の外にいる場合と P が偽の場合を区別しましょう。

左側から任意の元を一つ取り、右側の所属条件を満たすことを確かめましょう。
"

/-- 限定して作った集合は元の集合の部分集合。 -/
Statement {α : Type*} (A : Set α) (P : α → Prop) : TextII.restrictSet A P ⊆ A := by
  Hint (strict := true) "部分集合の任意の元 x と所属の証明 hx を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro x hx`"
  intro x hx
  Hint (strict := true) "連言の第一成分が元の集合への所属です。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hx}.1`"
  exact hx.1

Conclusion "
### 証明を振り返る
絞り込み後の元は必ず出発点の A に属しています。条件 P がどんな性質であっても、元が増えることはありません。
"
