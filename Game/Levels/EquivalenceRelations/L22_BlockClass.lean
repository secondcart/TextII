import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 22
Title "分割の復元の準備：ブロックと同値類の一致"

Introduction "a がブロック S に属するとき、a の新しい同値類は S そのものになります。"

/-- 分割の復元の準備：ブロックと同値類の一致。表示された命題を証明してください。 -/
Statement {α : Type*} {P : Set (Set α)} (hP : TextII.IsPartition P) (S : Set α) (hS : S ∈ P) (a : α) (ha : a ∈ S) : TextII.eqClass (TextII.sameBlock P) a = S := by
  Hint "集合の外延性を一段適用します。"
  apply Set.ext
  Hint "任意の元 x を取ります。"
  intro x
  Hint "左側の同値類の定義を展開します。"
  change TextII.sameBlock P x a ↔ x ∈ S
  Hint "二方向に分けます。"
  constructor
  Hint "x と a が同じブロックに属すると仮定します。"
  intro hx
  Hint "共通のブロック T を取り出します。"
  rcases hx with ⟨T, hT, hxT, haT⟩
  Hint "a が双方に属するので T=S です。"
  have hTS : T = S := hP.2.1 T hT S hS a haT ha
  Hint "目標を x が T に属することに変えます。"
  rw [← hTS]
  Hint "所属条件は既にあります。"
  exact hxT
  Hint "逆向きでは x が S に属すると仮定します。"
  intro hx
  Hint "x と a を含むブロックとして S を選びます。"
  exact ⟨S, hS, hx, ha⟩


NewTheorem TextII.relationRoundTrip

Conclusion "分割を復元するための補助定理です。"
