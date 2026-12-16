import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 17
Title "分割から作る関係：反射性"

Introduction "
今度は分割 P から関係を作ります。`sameBlock P a b` は両方を含むブロックが少なくとも一つあるという意味です。a と a の場合を考えます。
"

/-- 分割から作る関係：反射性。 -/
Statement {α : Type*} {P : Set (Set α)} (hP : TextII.IsPartition P) : TextII.RelRefl (TextII.sameBlock P) := by
  Hint (strict := true) "任意の元 a を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro a`"
  intro a
  Hint (strict := true) "全体を覆う条件から {a} を含むブロック S を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hP}.2.2 {a} with ⟨S, hS, ha⟩`"
  rcases hP.2.2 a with ⟨S, hS, ha⟩
  Hint (strict := true) "{a} と {a} が同じブロックに属することを示します。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨{S}, {hS}, {ha}, {ha}⟩`"
  exact ⟨S, hS, ha, ha⟩

NewDefinition TextII.sameBlock
NewTheorem TextII.classesPartition

Conclusion "
### 紙の証明
分割が全体を覆うので a を含むブロック S を取れます。a が S に属するという同じ事実を二回使えば、a と自分自身が同じブロックに入ることが分かります。
"
