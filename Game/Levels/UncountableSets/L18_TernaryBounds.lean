import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 18
Title "三進級数の値は0以上1以下"

Introduction "三進級数の値は0以上1以下。\n\nこの問題の最初の方針：結論を構成する条件を個別に示す。まず表示ヒントを参考に考え、入力が分からなければ Next hint を開きましょう。"

/-- 三進級数の値は0以上1以下。 -/
Statement (s : TextII.BitSeq) : 0 ≤ TextII.ternary s ∧ TextII.ternary s ≤ 1 := by
  Hint "上下の評価に分けます。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "各項が非負なので和も非負です。"
  Hint (hidden := true) "入力例：`exact tsum_nonneg (TextII.termNonneg s)`。変数名は画面に合わせてください。"
  exact tsum_nonneg (TextII.termNonneg s)
  Hint (strict := true) "各項が重み以下であることと両級数の収束から総和の大小を得ます。"
  Hint (hidden := true) "入力例：`have h := Summable.tsum_le_tsum (TextII.termLe s) (TextII.termSummable s) TextII.weightSummable`。変数名は画面に合わせてください。"
  have h := Summable.tsum_le_tsum (TextII.termLe s) (TextII.termSummable s) TextII.weightSummable
  Hint "重みの和が1であることを使います。"
  Hint (hidden := true) "入力例：`rw [TextII.weightSum] at h`。変数名は画面に合わせてください。"
  rw [TextII.weightSum] at h
  Hint "左辺は ternary s の定義と一致します。"
  Hint (hidden := true) "入力例：`exact h`。変数名は画面に合わせてください。"
  exact h

NewDefinition TextII.ternary
NewTheorem tsum_nonneg Summable.tsum_le_tsum TextII.termSummable TextII.weightSum

Conclusion "証明完了。次の問題でも今回の考え方を利用します。\n\n### 証明の流れとLeanの対応\n1. 結論を構成する条件を個別に示す。 上下の評価に分けます。 Lean：`constructor`\n2. 得られた証明を現在の結論に適用する。 各項が非負なので和も非負です。 Lean：`exact tsum_nonneg (TextII.termNonneg s)`\n3. 後で利用する中間結果を証明する。 各項が重み以下であることと両級数の収束から総和の大小を得ます。 Lean：`have h := Summable.tsum_le_tsum (TextII.termLe s) (TextII.termSummable s) TextII.weightSummable`\n4. 等式または同値を用いて書き換える。 重みの和が1であることを使います。 Lean：`rw [TextII.weightSum] at h`\n5. 得られた証明を現在の結論に適用する。 左辺は ternary s の定義と一致します。 Lean：`exact h`"
