import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 17
Title "分割から作る関係：反射性"

Introduction "
分割 P から二項関係を作ります。`TextII.sameBlock P a b` は a と b の両方を含むブロックがあるという意味です。`hP : TextII.IsPartition P` の三条件は `hP.1`、`hP.2.1`、`hP.2.2` で順に取り出せます。a を含むブロックを探すにはどの条件が必要ですか。
"

/-- 分割から作る関係：反射性。 -/
Statement {α : Type*} {P : Set (Set α)} (hP : TextII.IsPartition P) : TextII.RelRefl (TextII.sameBlock P) := by
  Hint "任意の元 a を取ります。"
  Hint (hidden := true) "入力例　`intro a`"
  intro a
  Hint (strict := true) "全体を覆う条件から {a} を含むブロック S を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hP}.2.2 {a} with ⟨S, hS, ha⟩`"
  rcases hP.2.2 a with ⟨S, hS, ha⟩
  Hint "{a} と {a} が同じブロックに属することを示します。"
  Hint (hidden := true) "入力例　`exact ⟨{S}, {hS}, {ha}, {ha}⟩`"
  exact ⟨S, hS, ha, ha⟩

NewDefinition TextII.sameBlock
NewTheorem TextII.classesPartition

Conclusion "
### 紙の証明
分割が全体を覆うので a を含むブロック S を取れます。a が S に属するという同じ事実を二回使えば、a と自分自身が同じブロックに入ることが分かります。
"
