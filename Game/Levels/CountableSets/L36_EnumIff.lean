import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 36
Title "非空集合の可算性と列挙"

Introduction "非空集合の可算性と列挙。各段階で仮定とゴールの対応を確認しましょう。"

/-- 非空集合の可算性と列挙。 -/
Statement (α : Type*) [Nonempty α] : Countable α ↔ ∃ e : ℕ → α, Function.Surjective e := by
  Hint "二方向を証明します。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "可算性を仮定します。"
  Hint (hidden := true) "入力例：`intro hc`。変数名は画面に合わせてください。"
  intro hc
  Hint "可算性を型クラスとして導入します。"
  Hint (hidden := true) "入力例：`letI : Countable α := hc`。変数名は画面に合わせてください。"
  letI : Countable α := hc
  Hint "非空可算型の列挙を得ます。"
  Hint (hidden := true) "入力例：`exact exists_surjective_nat α`。変数名は画面に合わせてください。"
  exact exists_surjective_nat α
  Hint "全射の存在を仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint "列挙写像と全射性を取り出します。"
  Hint (hidden := true) "入力例：`rcases h with ⟨e, he⟩`。変数名は画面に合わせてください。"
  rcases h with ⟨e, he⟩
  Hint "最初の番号を使った可算性の定理を利用します。"
  Hint (hidden := true) "入力例：`exact TextII.countableFromEnumeration e he`。変数名は画面に合わせてください。"
  exact TextII.countableFromEnumeration e he

NewTheorem exists_surjective_nat TextII.countableRange

Conclusion "証明完了。ここで確認した内容を次の問題でも利用します。\n\n### 証明の流れとLeanの対応\n1. 結論を構成する条件を個別に示す。 二方向を証明します。 Lean：`constructor`\n2. 仮定を置くか、任意の対象を固定する。 可算性を仮定します。 Lean：`intro hc`\n3. 現在のゴールに対応する証明操作を行う。 可算性を型クラスとして導入します。 Lean：`letI : Countable α := hc`\n4. 得られた証明を現在の結論に適用する。 非空可算型の列挙を得ます。 Lean：`exact exists_surjective_nat α`\n5. 仮定を置くか、任意の対象を固定する。 全射の存在を仮定します。 Lean：`intro h`\n6. 仮定を分解し、必要な証人や条件を取り出す。 列挙写像と全射性を取り出します。 Lean：`rcases h with ⟨e, he⟩`\n7. 得られた証明を現在の結論に適用する。 最初の番号を使った可算性の定理を利用します。 Lean：`exact TextII.countableFromEnumeration e he`"
