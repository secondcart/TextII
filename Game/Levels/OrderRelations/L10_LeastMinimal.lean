import Game.Topics.OrderRelations

World "OrderRelations"
Level 10
Title "最小元なら極小元"

Introduction "最大元と極大元の関係の双対です。"

/-- 最小元なら極小元。表示された命題を証明してください。 -/
Statement {α : Type*} {R : α → α → Prop} {B : Set α} {m : α} (hR : TextII.IsPartialRel R) (hm : TextII.LeastIn R B m) : TextII.MinimalIn R B m := by
  Hint "所属の証明は既にあります。"
  Hint (hidden := true) "入力例：`refine ⟨hm.1, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨hm.1, ?_⟩
  Hint "m より真に小さい元が存在すると仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint "証人と三条件を取り出します。"
  Hint (hidden := true) "入力例：`rcases h with ⟨b, hb, hbm, hne⟩`。変数名は画面に合わせてください。"
  rcases h with ⟨b, hb, hbm, hne⟩
  Hint (strict := true) "最小元なので m は b 以下です。"
  Hint (hidden := true) "入力例：`have hmb : R m b := hm.2 b hb`。変数名は画面に合わせてください。"
  have hmb : R m b := hm.2 b hb
  Hint "反対称性から b = m となり矛盾します。"
  Hint (hidden := true) "入力例：`exact hne (hR.2.1 b m hbm hmb)`。変数名は画面に合わせてください。"
  exact hne (hR.2.1 b m hbm hmb)

NewDefinition TextII.MinimalIn
NewTheorem TextII.greatestMaximal

Conclusion "最小元なら極小元です。\n\n### 証明の流れとLeanの対応\n1. 現在のゴールに対応する証明操作を行う。 所属の証明は既にあります。 Lean：`refine ⟨hm.1, ?_⟩`\n2. 仮定を置くか、任意の対象を固定する。 m より真に小さい元が存在すると仮定します。 Lean：`intro h`\n3. 仮定を分解し、必要な証人や条件を取り出す。 証人と三条件を取り出します。 Lean：`rcases h with ⟨b, hb, hbm, hne⟩`\n4. 後で利用する中間結果を証明する。 最小元なので m は b 以下です。 Lean：`have hmb : R m b := hm.2 b hb`\n5. 得られた証明を現在の結論に適用する。 反対称性から b = m となり矛盾します。 Lean：`exact hne (hR.2.1 b m hbm hmb)`"
