import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 22
Title "分割の復元の準備：ブロックと同値類の一致"

Introduction "
分割の一つのブロック S とその元 a を固定します。新しい関係での a の同値類に入る x と、S の元 x を比べてください。
"

/-- 分割の復元の準備：ブロックと同値類の一致。 -/
Statement {α : Type*} {P : Set (Set α)} (hP : TextII.IsPartition P) (S : Set α) (hS : S ∈ P) (a : α) (ha : a ∈ S) : TextII.eqClass (TextII.sameBlock P) a = S := by
  Hint "外延性を使い、任意の元 x が同値類とブロックに属する条件を比べましょう。"
  Hint (hidden := true) "入力例　`ext x`"
  ext x
  Hint "左側の同値類の定義を展開します。"
  Hint (hidden := true) "入力例　`simp only [TextII.mem_eqClass]`"
  simp only [TextII.mem_eqClass]
  Hint "同値を二方向に分けます。最初は `TextII.sameBlock {P} {x} {a} → {x} ∈ {S}` です。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "{x} と {a} が同じブロックに属すると仮定します。"
  Hint (hidden := true) "入力例　`intro hx`"
  intro hx
  Hint "共通のブロック T を取り出します。"
  Hint (hidden := true) "入力例　`rcases {hx} with ⟨T, hT, hxT, haT⟩`"
  rcases hx with ⟨T, hT, hxT, haT⟩
  Hint (strict := true) "{T} と {S} の共通の元は {a} です。分割のどの条件から二つのブロックの等号を得られますか。"
  Hint (hidden := true) (strict := true) "入力例　`have hTS : {T} = {S} := {hP}.2.1 {T} {hT} {S} {hS} {a} {haT} {ha}`"
  have hTS : T = S := hP.2.1 T hT S hS a haT ha
  Hint "目標を {x} が {T} に属することに変えます。"
  Hint (hidden := true) "入力例　`rw [← {hTS}]`"
  rw [← hTS]
  Hint "目標は `{x} ∈ {T}` です。所属条件は既にあります。"
  Hint (hidden := true) "入力例　`exact {hxT}`"
  exact hxT
  Hint "逆向きでは {x} が {S} に属すると仮定します。"
  Hint (hidden := true) "入力例　`intro hx`"
  intro hx
  Hint "いまある二つの所属の証明をそのまま使えるブロックはどれでしょうか。"
  Hint (hidden := true) "入力例　`exact ⟨{S}, {hS}, {hx}, {ha}⟩`"
  exact ⟨S, hS, hx, ha⟩

NewTheorem TextII.relationRoundTrip

Conclusion "
### 紙の証明
a と x を含むブロック T があれば、T と S は a を共有するので一致し、x は S に属します。逆に x が S に属すれば S 自身が a と x の共通ブロックです。よって二つの集合は一致します。
"
