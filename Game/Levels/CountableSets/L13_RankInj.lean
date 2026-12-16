import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 13
Title "自然数への番号付けは単射"

Introduction "自然数への番号付けは単射。各段階で仮定とゴールの対応を確認しましょう。"

/-- 自然数への番号付けは単射。 -/
Statement : Function.Injective TextII.intRank := by
  Hint "自然数としての番号が等しいと仮定します。"
  Hint (hidden := true) "入力例：`intro a b hab`。変数名は画面に合わせてください。"
  intro a b hab
  Hint (strict := true) "等号の両辺を整数に変換します。"
  Hint (hidden := true) "入力例：`have h := congrArg (fun n : ℕ => (n : ℤ)) hab`。変数名は画面に合わせてください。"
  have h := congrArg (fun n : ℕ => (n : ℤ)) hab
  Hint "等号の型を明示します。"
  Hint (hidden := true) "入力例：`change (TextII.intRank a : ℤ) = (TextII.intRank b : ℤ) at h`。変数名は画面に合わせてください。"
  change (TextII.intRank a : ℤ) = (TextII.intRank b : ℤ) at h
  Hint "整数の番号付けの等号に戻します。"
  Hint (hidden := true) "入力例：`rw [TextII.intRankCast a, TextII.intRankCast b] at h`。変数名は画面に合わせてください。"
  rw [TextII.intRankCast a, TextII.intRankCast b] at h
  Hint "整数の番号付けの単射性を適用します。"
  Hint (hidden := true) "入力例：`exact TextII.intRankZInj h`。変数名は画面に合わせてください。"
  exact TextII.intRankZInj h

NewTheorem TextII.intRankZInj

Conclusion "証明完了。ここで確認した内容を次の問題でも利用します。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 自然数としての番号が等しいと仮定します。 Lean：`intro a b hab`\n2. 後で利用する中間結果を証明する。 等号の両辺を整数に変換します。 Lean：`have h := congrArg (fun n : ℕ => (n : ℤ)) hab`\n3. 定義上等しい具体的な式に読み替える。 等号の型を明示します。 Lean：`change (TextII.intRank a : ℤ) = (TextII.intRank b : ℤ) at h`\n4. 等式または同値を用いて書き換える。 整数の番号付けの等号に戻します。 Lean：`rw [TextII.intRankCast a, TextII.intRankCast b] at h`\n5. 得られた証明を現在の結論に適用する。 整数の番号付けの単射性を適用します。 Lean：`exact TextII.intRankZInj h`"
