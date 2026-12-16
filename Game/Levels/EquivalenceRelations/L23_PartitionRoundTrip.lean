import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 23
Title "分割を一往復して復元する"

Introduction "
分割 P に戻れるかを、集合族の等号として示します。外延性の後に取る S は元の型の要素ではなく、その型の部分集合です。
"

/-- 分割を一往復して復元する。 -/
Statement {α : Type*} {P : Set (Set α)} (hP : TextII.IsPartition P) : TextII.classes (TextII.sameBlock P) = P := by
  Hint (strict := true) "集合の集合の等号なので外延性を一段だけ適用します。"
  Hint (hidden := true) (strict := true) "入力例　`apply Set.ext`"
  apply Set.ext
  Hint (strict := true) "任意の集合 S を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro S`"
  intro S
  Hint (strict := true) "同値を二方向に分けます。最初は `{S} ∈ TextII.classes (TextII.sameBlock {P}) → {S} ∈ {P}` です。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "{S} が新しい同値類全体に属すると仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro hS`"
  intro hS
  Hint (strict := true) "{S} を指定する代表元 a を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hS} with ⟨a, heq⟩`"
  rcases hS with ⟨a, heq⟩
  Hint (strict := true) "{S} を {a} の同値類に置き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`subst {S}`"
  subst S
  Hint (strict := true) "{a} を含む元のブロック T を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hP}.2.2 {a} with ⟨T, hT, ha⟩`"
  rcases hP.2.2 a with ⟨T, hT, ha⟩
  Hint (strict := true) "{a} の同値類を {T} に書き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`rw [TextII.blockClassEq {hP} {T} {hT} {a} {ha}]`"
  rw [TextII.blockClassEq hP T hT a ha]
  Hint (strict := true) "目標は `{T} ∈ {P}` です。{T} は元の分割に属します。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hT}`"
  exact hT
  Hint (strict := true) "逆向きでは {S} が元の分割に属すると仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro hS`"
  intro hS
  Hint (strict := true) "非空性から {S} の元 a を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hP}.1 {S} {hS} with ⟨a, ha⟩`"
  rcases hP.1 S hS with ⟨a, ha⟩
  Hint (strict := true) "{a} を代表元として {S} を同値類で表します。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨{a}, ?_⟩`"
  refine ⟨a, ?_⟩
  Hint (strict := true) "右辺の同値類を {S} に書き換えて等号を閉じます。"
  Hint (hidden := true) (strict := true) "入力例　`rw [TextII.blockClassEq {hP} {S} {hS} {a} {ha}]`"
  rw [TextII.blockClassEq hP S hS a ha]

NewTheorem TextII.blockClassEq

Conclusion "
### 紙の証明
新しい同値類の代表元 a は P のあるブロックに入り、前問からその類はこのブロックに一致します。逆に P の各ブロックは空でないので代表元を選べます。その元の類が元のブロックです。よって集合族は一致します。
"
