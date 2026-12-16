import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 9
Title "中間集合の反例：最初は非全射"

Introduction "oneToTwo は常に false を返すため true に到達しません。"

/-- 中間集合の反例：最初は非全射。 -/
Statement : ¬ Function.Surjective TextII.oneToTwo := by
  Hint "全射であると仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint "true に到達する入力を取り出します。"
  Hint (hidden := true) "入力例：`rcases h true with ⟨a, ha⟩`。変数名は画面に合わせてください。"
  rcases h true with ⟨a, ha⟩
  Hint "定義を展開して矛盾する等号にします。"
  Hint (hidden := true) "入力例：`change false = true at ha`。変数名は画面に合わせてください。"
  change false = true at ha
  Hint "false と true の等号は成立し得ません。"
  Hint (hidden := true) "入力例：`cases ha`。変数名は画面に合わせてください。"
  cases ha

NewTheorem TextII.middleCompBijective

Conclusion "合成が全単射でも最初は全射とは限りません。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 全射であると仮定します。 Lean：`intro h`\n2. 仮定を分解し、必要な証人や条件を取り出す。 true に到達する入力を取り出します。 Lean：`rcases h true with ⟨a, ha⟩`\n3. 定義上等しい具体的な式に読み替える。 定義を展開して矛盾する等号にします。 Lean：`change false = true at ha`\n4. 現在のゴールに対応する証明操作を行う。 false と true の等号は成立し得ません。 Lean：`cases ha`"
