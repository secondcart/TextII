import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 2
Title "3を法とする合同：成立"

Introduction "modRel d m n は m-n=d*k を満たす整数 k が存在することです。第一引数 d を固定すると整数上の二項関係になります。"

/-- 3を法とする合同：成立。表示された命題を証明してください。 -/
Statement : TextII.modRel 3 1 4 := by
  Hint "合同関係を存在命題へ展開します。"
  Hint (hidden := true) "入力例：`unfold TextII.modRel`。変数名は画面に合わせてください。"
  unfold TextII.modRel
  Hint "1-4=3*(-1) なので -1 を選びます。"
  Hint (hidden := true) "入力例：`refine ⟨-1, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨-1, ?_⟩
  Hint "残る等式を計算します。"
  Hint (hidden := true) "入力例：`norm_num`。変数名は画面に合わせてください。"
  norm_num

NewDefinition TextII.modRel

Conclusion "証人は負の整数でも構いません。\n\n### 証明の流れとLeanの対応\n1. 定義を展開する。 合同関係を存在命題へ展開します。 Lean：`unfold TextII.modRel`\n2. 現在のゴールに対応する証明操作を行う。 1-4=3*(-1) なので -1 を選びます。 Lean：`refine ⟨-1, ?_⟩`\n3. 具体的な数値を計算する。 残る等式を計算します。 Lean：`norm_num`"
