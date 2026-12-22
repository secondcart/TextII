import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 36
Title "非空集合の可算性と列挙"

Introduction "
第34問の逆向きにも進めるでしょうか。可算な型から列挙を作るとき、番号が余った位置にも何か値を入れなければなりません。ここで `[Nonempty α]` を仮定します。
"

/-- 非空集合の可算性と列挙。 -/
Statement (α : Type*) [Nonempty α] : Countable α ↔ ∃ e : ℕ → α, Function.Surjective e := by
  Hint "同値を二方向に分けます。最初は `Countable {α} → ∃ e, Function.Surjective e` です。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "まず番号付けが存在すると仮定し、すべての元が現れる列を作ります。"
  Hint (hidden := true) "入力例　`intro hc`"
  intro hc
  Hint (strict := true) "可算性を型クラスとして導入します。"
  Hint (hidden := true) (strict := true) "入力例　`letI : Countable {α} := {hc}`"
  letI : Countable α := hc
  Hint "目標は `∃ e, Function.Surjective e` です。非空可算型の列挙を得ます。"
  Hint (hidden := true) "入力例　`exact exists_surjective_nat {α}`"
  exact exists_surjective_nat α
  Hint "全射の存在を仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "列挙写像と全射性を取り出します。"
  Hint (hidden := true) "入力例　`rcases {h} with ⟨e, he⟩`"
  rcases h with ⟨e, he⟩
  Hint "最初の番号を使った可算性の定理を利用します。"
  Hint (hidden := true) "入力例　`exact TextII.countableFromEnumeration {e} {he}`"
  exact TextII.countableFromEnumeration e he

NewTheorem exists_surjective_nat TextII.countableRange

Conclusion "
### 証明を振り返る
可算なら単射で各元に番号を付け、余った番号には決めておいた一つの元を入れます。これで全射ができます。逆向きは第34問です。非空性を使うのは番号の空きを埋めるときです。
"
