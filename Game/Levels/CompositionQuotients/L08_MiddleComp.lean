import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 8
Title "中間集合の反例：合成は全単射"

Introduction "第14回の oneToTwo と twoToOne を再利用します。Unit は一元型です。"

/-- 中間集合の反例：合成は全単射。 -/
Statement : Function.Bijective (TextII.twoToOne ∘ TextII.oneToTwo) := by
  Hint "単射性と全射性を分けます。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "単射性の仮定を導入します。"
  Hint (hidden := true) "入力例：`intro a b hab`。変数名は画面に合わせてください。"
  intro a b hab
  Hint "Unit の元 a の場合分けをします。"
  Hint (hidden := true) "入力例：`cases a`。変数名は画面に合わせてください。"
  cases a
  Hint "Unit の元 b の場合分けをします。"
  Hint (hidden := true) "入力例：`cases b`。変数名は画面に合わせてください。"
  cases b
  Hint "両者は同じ元です。"
  Hint (hidden := true) "入力例：`rfl`。変数名は画面に合わせてください。"
  rfl
  Hint "任意の出力 c を取ります。"
  Hint (hidden := true) "入力例：`intro c`。変数名は画面に合わせてください。"
  intro c
  Hint "Unit の唯一の元の場合に帰着します。"
  Hint (hidden := true) "入力例：`cases c`。変数名は画面に合わせてください。"
  cases c
  Hint "証人 () とその等号を与えます。"
  Hint (hidden := true) "入力例：`exact ⟨(), rfl⟩`。変数名は画面に合わせてください。"
  exact ⟨(), rfl⟩

NewTheorem TextII.exercise16_2

Conclusion "中間集合 Bool の true は合成では使われません。\n\n### 証明の流れとLeanの対応\n1. 結論を構成する条件を個別に示す。 単射性と全射性を分けます。 Lean：`constructor`\n2. 仮定を置くか、任意の対象を固定する。 単射性の仮定を導入します。 Lean：`intro a b hab`\n3. 現在のゴールに対応する証明操作を行う。 Unit の元 a の場合分けをします。 Lean：`cases a`\n4. 現在のゴールに対応する証明操作を行う。 Unit の元 b の場合分けをします。 Lean：`cases b`\n5. 両辺が定義上等しいことを確認する。 両者は同じ元です。 Lean：`rfl`\n6. 仮定を置くか、任意の対象を固定する。 任意の出力 c を取ります。 Lean：`intro c`\n7. 現在のゴールに対応する証明操作を行う。 Unit の唯一の元の場合に帰着します。 Lean：`cases c`\n8. 得られた証明を現在の結論に適用する。 証人 () とその等号を与えます。 Lean：`exact ⟨(), rfl⟩`"
