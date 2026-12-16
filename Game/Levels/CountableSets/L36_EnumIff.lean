import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 36
Title "非空集合の可算性と列挙"

Introduction "
同じ値が何度も現れる列挙から単射を作るには、各値が最初に現れる番号を選びます。値の存在と最小性を区別しましょう。

左側から右側を導くときと、右側から左側を導くときで、使える仮定はどう変わるでしょうか。
"

/-- 非空集合の可算性と列挙。 -/
Statement (α : Type*) [Nonempty α] : Countable α ↔ ∃ e : ℕ → α, Function.Surjective e := by
  Hint (strict := true) "同値を二方向に分けます。最初は `Countable {α} → ∃ e, Function.Surjective e` です。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "含意の前提を仮定に移し、結論を目標に残します。"
  Hint (hidden := true) (strict := true) "入力例　`intro hc`"
  intro hc
  Hint (strict := true) "可算性を型クラスとして導入します。"
  Hint (hidden := true) (strict := true) "入力例　`letI : Countable {α} := {hc}`"
  letI : Countable α := hc
  Hint (strict := true) "目標は `∃ e, Function.Surjective e` です。非空可算型の列挙を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`exact exists_surjective_nat {α}`"
  exact exists_surjective_nat α
  Hint (strict := true) "全射の存在を仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "列挙写像と全射性を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with ⟨e, he⟩`"
  rcases h with ⟨e, he⟩
  Hint (strict := true) "最初の番号を使った可算性の定理を利用します。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.countableFromEnumeration {e} {he}`"
  exact TextII.countableFromEnumeration e he

NewTheorem exists_surjective_nat TextII.countableRange

Conclusion "
### 証明を振り返る
空でない可算集合なら、未使用の番号を一つの固定した元に割り当てて列挙できます。逆に列挙があれば最初の出現番号で可算性が従います。
"
