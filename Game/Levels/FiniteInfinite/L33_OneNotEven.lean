import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 33
Title "1 は正の偶数に属さない"

Introduction "正の自然数1を反例にします。"

/-- 1 は正の偶数に属さない。 -/
Statement : TextII.posOne ∉ TextII.positiveEvens := by
  Hint "1 が正の偶数だと仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint "二倍する前の元と等式を得ます。"
  Hint (hidden := true) "入力例：`rcases h with ⟨n, hn⟩`。変数名は画面に合わせてください。"
  rcases h with ⟨n, hn⟩
  Hint "値を展開します。"
  Hint (hidden := true) "入力例：`change 1 = 2 * n.val at hn`。変数名は画面に合わせてください。"
  change 1 = 2 * n.val at hn
  Hint "自然数の二倍が1になることはありません。"
  Hint (hidden := true) "入力例：`omega`。変数名は画面に合わせてください。"
  omega

NewDefinition TextII.posOne
NewTheorem TextII.doubleToEvensBijective

Conclusion "真部分集合であることを示す反例を得ました。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 1 が正の偶数だと仮定します。 Lean：`intro h`\n2. 仮定を分解し、必要な証人や条件を取り出す。 二倍する前の元と等式を得ます。 Lean：`rcases h with ⟨n, hn⟩`\n3. 定義上等しい具体的な式に読み替える。 値を展開します。 Lean：`change 1 = 2 * n.val at hn`\n4. 整数・自然数の線形算術を確認する。 自然数の二倍が1になることはありません。 Lean：`omega`"
