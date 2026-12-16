import Game.Topics.Relations

World "Relations"
Level 8
Title "部分集合上の反射性"

Introduction "
RelReflOn A R は A の元だけについて反射性を要求します。型全体での反射性から、任意の部分集合上の反射性が従います。
"

/-- 部分集合上の反射性。 -/
Statement {α : Type*} (A : Set α) (R : α → α → Prop) (h : TextII.RelRefl R) : TextII.RelReflOn A R := by
  Hint (strict := true) "部分集合上の反射性の定義を展開します。"
  Hint (hidden := true) (strict := true) "入力例　`unfold TextII.RelReflOn`"
  unfold TextII.RelReflOn
  Hint (strict := true) "{A} の任意の元 a と所属条件 ha を導入します。"
  Hint (hidden := true) (strict := true) "入力例　`intro a ha`"
  intro a ha
  Hint (strict := true) "型全体の反射性を仮定 {h} で展開します。"
  Hint (hidden := true) (strict := true) "入力例　`unfold TextII.RelRefl at {h}`"
  unfold TextII.RelRefl at h
  Hint (strict := true) "全称命題 {h} を {a} に適用します。"
  Hint (hidden := true) (strict := true) "入力例　`exact {h} {a}`"
  exact h a

NewDefinition TextII.RelReflOn

Conclusion "
### 証明を振り返る
全体で任意の元が自分自身と関係するなら、A の元も例外ではありません。反射性は台集合を狭めても保たれます。
"
