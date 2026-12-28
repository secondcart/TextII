import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 23
Title "分割を一往復して復元する"

Introduction "
分割 P から関係を作り、その同値類を集めると元の P に戻るでしょうか。集合族を外延性で比べるとき、任意に取る S の型は `Set α` です。どの元を代表元にできるかは分割の条件から考えましょう。
"

/-- 分割を一往復して復元する。 -/
Statement {α : Type*} {P : Set (Set α)} (hP : TextII.IsPartition P) : TextII.classes (TextII.sameBlock P) = P := by
  Hint "集合族の外延性を使います。比べるのは任意の集合 S がどちらの族に属するかです。"
  Hint (hidden := true) "入力例　`ext S`"
  ext S
  Hint "同値を二方向に分けます。最初は `{S} ∈ TextII.classes (TextII.sameBlock {P}) → {S} ∈ {P}` です。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "{S} が新しい同値類全体に属すると仮定します。"
  Hint (hidden := true) "入力例　`intro hS`"
  intro hS
  Hint "{S} を指定する代表元 a を取り出します。"
  Hint (hidden := true) "入力例　`rcases {hS} with ⟨a, heq⟩`"
  rcases hS with ⟨a, heq⟩
  Hint "{S} を {a} の同値類に置き換えます。"
  Hint (hidden := true) "入力例　`subst {S}`"
  subst S
  Hint (strict := true) "{a} を含む元のブロック T を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hP}.2.2 {a} with ⟨T, hT, ha⟩`"
  rcases hP.2.2 a with ⟨T, hT, ha⟩
  Hint "{a} の同値類を {T} に書き換えます。"
  Hint (hidden := true) "入力例　`rw [TextII.blockClassEq {hP} {T} {hT} {a} {ha}]`"
  rw [TextII.blockClassEq hP T hT a ha]
  Hint "目標は `{T} ∈ {P}` です。{T} は元の分割に属します。"
  Hint (hidden := true) "入力例　`exact {hT}`"
  exact hT
  Hint "逆向きでは {S} が元の分割に属すると仮定します。"
  Hint (hidden := true) "入力例　`intro hS`"
  intro hS
  Hint (strict := true) "非空性から {S} の元 a を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hP}.1 {S} {hS} with ⟨a, ha⟩`"
  rcases hP.1 S hS with ⟨a, ha⟩
  Hint "{a} を代表元として {S} を同値類で表します。"
  Hint (hidden := true) "入力例　`refine ⟨{a}, ?_⟩`"
  refine ⟨a, ?_⟩
  Hint "右辺の同値類を {S} に書き換えて等号を閉じます。"
  Hint (hidden := true) "入力例　`rw [TextII.blockClassEq {hP} {S} {hS} {a} {ha}]`"
  rw [TextII.blockClassEq hP S hS a ha]

NewTheorem TextII.blockClassEq

Conclusion "
### 紙の証明
新しい同値類の代表元 a は P のあるブロックに入り、第22問の `TextII.blockClassEq` により、その類はこのブロックに一致します。逆に P の各ブロックは空でないので代表元を選べます。その元の類が元のブロックです。よって集合族は一致します。
"
