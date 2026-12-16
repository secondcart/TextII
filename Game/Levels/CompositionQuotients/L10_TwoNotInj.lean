import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 10
Title "中間集合の反例：最後は非単射"

Introduction "twoToOne は false と true をともに () に送ります。"

/-- 中間集合の反例：最後は非単射。 -/
Statement : ¬ Function.Injective TextII.twoToOne := by
  Hint "単射と仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint (strict := true) "二つの出力が等しいことを補助命題にします。"
  Hint (hidden := true) "入力例：`have heq : TextII.twoToOne false = TextII.twoToOne true := rfl`。変数名は画面に合わせてください。"
  have heq : TextII.twoToOne false = TextII.twoToOne true := rfl
  Hint (strict := true) "単射性で入力も等しくなることを導きます。"
  Hint (hidden := true) "入力例：`have hbad : false = true := h heq`。変数名は画面に合わせてください。"
  have hbad : false = true := h heq
  Hint "矛盾する等号から目標を閉じます。"
  Hint (hidden := true) "入力例：`cases hbad`。変数名は画面に合わせてください。"
  cases hbad

NewTheorem TextII.oneToTwoNotSurjective

Conclusion "合成が全単射でも最後は単射とは限りません。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 単射と仮定します。 Lean：`intro h`\n2. 後で利用する中間結果を証明する。 二つの出力が等しいことを補助命題にします。 Lean：`have heq : TextII.twoToOne false = TextII.twoToOne true := rfl`\n3. 後で利用する中間結果を証明する。 単射性で入力も等しくなることを導きます。 Lean：`have hbad : false = true := h heq`\n4. 現在のゴールに対応する証明操作を行う。 矛盾する等号から目標を閉じます。 Lean：`cases hbad`"
