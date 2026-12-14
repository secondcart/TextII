import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 36
Title "非空集合の可算性と列挙"

Introduction "非空集合の可算性と列挙。各段階で仮定とゴールの対応を確認しましょう。"

/-- 非空集合の可算性と列挙。 -/
Statement (α : Type*) [Nonempty α] : Countable α ↔ ∃ e : ℕ → α, Function.Surjective e := by
  Hint "二方向を証明します。"
  constructor
  Hint "可算性を仮定します。"
  intro hc
  Hint "可算性を型クラスとして導入します。"
  letI : Countable α := hc
  Hint "非空可算型の列挙を得ます。"
  exact exists_surjective_nat α
  Hint "全射の存在を仮定します。"
  intro h
  Hint "列挙写像と全射性を取り出します。"
  rcases h with ⟨e, he⟩
  Hint "最初の番号を使った可算性の定理を利用します。"
  exact TextII.countableFromEnumeration e he

NewTheorem exists_surjective_nat TextII.countableRange

Conclusion "証明完了。ここで確認した内容を次の問題でも利用します。"
