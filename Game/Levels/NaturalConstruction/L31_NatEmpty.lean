import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 31
Title "教材用モデル：0には元がない"

Introduction "natMem は既存の自然数の大小関係です。自然数を集合論から構成したモデルそのものではありません。"

/-- 教材用モデル：0には元がない。 -/
Statement : TextII.EmptySpec TextII.natMem 0 := by
  Hint "0の元があると仮定します。"
  Hint (hidden := true) "入力例：`intro x hx`。変数名は画面に合わせてください。"
  intro x hx
  Hint "教材用の所属を通常の大小関係に直します。"
  Hint (hidden := true) "入力例：`change x < 0 at hx`。変数名は画面に合わせてください。"
  change x < 0 at hx
  Hint "自然数は0未満になりません。"
  Hint (hidden := true) "入力例：`omega`。変数名は画面に合わせてください。"
  omega

NewDefinition TextII.natMem
NewTheorem TextII.positiveInductionSet

Conclusion "教材用モデル：0には元がないを証明できました。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 0の元があると仮定します。 Lean：`intro x hx`\n2. 定義上等しい具体的な式に読み替える。 教材用の所属を通常の大小関係に直します。 Lean：`change x < 0 at hx`\n3. 整数・自然数の線形算術を確認する。 自然数は0未満になりません。 Lean：`omega`"
