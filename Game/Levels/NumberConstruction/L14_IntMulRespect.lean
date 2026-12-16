import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 14
Title "演習26.3(2)-B：両方の代表元を取り替える"

Introduction "演習26.3(2)-B：両方の代表元を取り替える。定義と既習の定理を一つずつ使いましょう。"

/-- 演習26.3(2)-B：両方の代表元を取り替える。 -/
Statement (p q p' q' : TextII.IntPair) (hp : TextII.intRel p p') (hq : TextII.intRel q q') : TextII.intRel (TextII.intMulPair p q) (TextII.intMulPair p' q') := by
  Hint "中間に第一代表元だけを変えた組を置きます。"
  Hint (hidden := true) "入力例：`apply TextII.intRelTrans _ (TextII.intMulPair p' q) _`。変数名は画面に合わせてください。"
  apply TextII.intRelTrans _ (TextII.intMulPair p' q) _
  Hint "第一代表元の取り替えを適用します。"
  Hint (hidden := true) "入力例：`exact TextII.intMulLeft p p' q hp`。変数名は画面に合わせてください。"
  exact TextII.intMulLeft p p' q hp
  Hint "第二代表元を第一に移します。"
  Hint (hidden := true) "入力例：`rw [TextII.intMulPairComm p' q, TextII.intMulPairComm p' q']`。変数名は画面に合わせてください。"
  rw [TextII.intMulPairComm p' q, TextII.intMulPairComm p' q']
  Hint "第一代表元の取り替えを再利用します。"
  Hint (hidden := true) "入力例：`exact TextII.intMulLeft q q' p' hq`。変数名は画面に合わせてください。"
  exact TextII.intMulLeft q q' p' hq

NewTheorem TextII.intMulPairComm

Conclusion "この問題をクリアしました。次の問題へ進みましょう。\n\n### 証明の流れとLeanの対応\n1. 結論を導く定理の前提を新たな目標とする。 中間に第一代表元だけを変えた組を置きます。 Lean：`apply TextII.intRelTrans _ (TextII.intMulPair p' q) _`\n2. 得られた証明を現在の結論に適用する。 第一代表元の取り替えを適用します。 Lean：`exact TextII.intMulLeft p p' q hp`\n3. 等式または同値を用いて書き換える。 第二代表元を第一に移します。 Lean：`rw [TextII.intMulPairComm p' q, TextII.intMulPairComm p' q']`\n4. 得られた証明を現在の結論に適用する。 第一代表元の取り替えを再利用します。 Lean：`exact TextII.intMulLeft q q' p' hq`"
