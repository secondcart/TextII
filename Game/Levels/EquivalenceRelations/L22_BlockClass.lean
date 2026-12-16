import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 22
Title "分割の復元の準備：ブロックと同値類の一致"

Introduction "
分割の一つのブロック S とその元 a を固定します。新しい関係での a の同値類に入る x と、S の元 x を比べてください。
"

/-- 分割の復元の準備：ブロックと同値類の一致。 -/
Statement {α : Type*} {P : Set (Set α)} (hP : TextII.IsPartition P) (S : Set α) (hS : S ∈ P) (a : α) (ha : a ∈ S) : TextII.eqClass (TextII.sameBlock P) a = S := by
  Hint (strict := true) "集合の外延性を一段適用します。"
  Hint (hidden := true) (strict := true) "入力例　`apply Set.ext`"
  apply Set.ext
  Hint (strict := true) "任意の元 x を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro x`"
  intro x
  Hint (strict := true) "左側の同値類の定義を展開します。"
  Hint (hidden := true) (strict := true) "入力例　`simp only [TextII.mem_eqClass]`"
  simp only [TextII.mem_eqClass]
  Hint (strict := true) "同値を二方向に分けます。最初は `TextII.sameBlock {P} {x} {a} → {x} ∈ {S}` です。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "{x} と {a} が同じブロックに属すると仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro hx`"
  intro hx
  Hint (strict := true) "共通のブロック T を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hx} with ⟨T, hT, hxT, haT⟩`"
  rcases hx with ⟨T, hT, hxT, haT⟩
  Hint (strict := true) "{a} が双方に属するので {T}={S} です。途中で使う `{T} = {S}` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hTS : {T} = {S} := {hP}.2.1 {T} {hT} {S} {hS} {a} {haT} {ha}`"
  have hTS : T = S := hP.2.1 T hT S hS a haT ha
  Hint (strict := true) "目標を {x} が {T} に属することに変えます。"
  Hint (hidden := true) (strict := true) "入力例　`rw [← {hTS}]`"
  rw [← hTS]
  Hint (strict := true) "目標は `{x} ∈ {T}` です。所属条件は既にあります。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hxT}`"
  exact hxT
  Hint (strict := true) "逆向きでは {x} が {S} に属すると仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro hx`"
  intro hx
  Hint (strict := true) "{x} と {a} を含むブロックとして {S} を選びます。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨{S}, {hS}, {hx}, {ha}⟩`"
  exact ⟨S, hS, hx, ha⟩

NewTheorem TextII.relationRoundTrip

Conclusion "
### 紙の証明
a と x を含むブロック T があれば、T と S は a を共有するので一致し、x は S に属します。逆に x が S に属すれば S 自身が a と x の共通ブロックです。よって二つの集合は一致します。
"
