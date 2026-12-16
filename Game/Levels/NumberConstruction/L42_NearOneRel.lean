import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 42
Title "例26.1：定数列1と近似列は同値"

Introduction "例26.1：定数列1と近似列は同値。定義と既習の定理を一つずつ使いましょう。"

/-- 例26.1：定数列1と近似列は同値。 -/
Statement : TextII.seqRel (TextII.constSeq 1) TextII.nearOneSeq := by
  Hint "任意の正の誤差を取ります。"
  Hint (hidden := true) "入力例：`intro ε hε`。変数名は画面に合わせてください。"
  intro ε hε
  Hint "逆数の評価を使います。"
  Hint (hidden := true) "入力例：`rcases TextII.recipSmall ε hε with ⟨N, hN⟩`。変数名は画面に合わせてください。"
  rcases TextII.recipSmall ε hε with ⟨N, hN⟩
  Hint "同じ添字を取ります。"
  Hint (hidden := true) "入力例：`refine ⟨N, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨N, ?_⟩
  Hint "十分先の項を取ります。"
  Hint (hidden := true) "入力例：`intro n hn`。変数名は画面に合わせてください。"
  intro n hn
  Hint "差を展開します。"
  Hint (hidden := true) "入力例：`change |1 - (1 + TextII.recip n)| < ε`。変数名は画面に合わせてください。"
  change |1 - (1 + TextII.recip n)| < ε
  Hint (strict := true) "差は逆数の符号反転です。"
  Hint (hidden := true) "入力例：`have he : 1 - (1 + TextII.recip n) = -TextII.recip n := by ring`。変数名は画面に合わせてください。"
  have he : 1 - (1 + TextII.recip n) = -TextII.recip n := by ring
  Hint "絶対値では符号が消えます。"
  Hint (hidden := true) "入力例：`rw [he, abs_neg]`。変数名は画面に合わせてください。"
  rw [he, abs_neg]
  Hint "逆数の評価を適用します。"
  Hint (hidden := true) "入力例：`exact hN n hn`。変数名は画面に合わせてください。"
  exact hN n hn

NewDefinition TextII.constSeq TextII.nearOneSeq
NewTheorem TextII.nearOneCauchy

Conclusion "この問題をクリアしました。次の問題へ進みましょう。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 任意の正の誤差を取ります。 Lean：`intro ε hε`\n2. 仮定を分解し、必要な証人や条件を取り出す。 逆数の評価を使います。 Lean：`rcases TextII.recipSmall ε hε with ⟨N, hN⟩`\n3. 現在のゴールに対応する証明操作を行う。 同じ添字を取ります。 Lean：`refine ⟨N, ?_⟩`\n4. 仮定を置くか、任意の対象を固定する。 十分先の項を取ります。 Lean：`intro n hn`\n5. 定義上等しい具体的な式に読み替える。 差を展開します。 Lean：`change |1 - (1 + TextII.recip n)| < ε`\n6. 後で利用する中間結果を証明する。 差は逆数の符号反転です。 Lean：`have he : 1 - (1 + TextII.recip n) = -TextII.recip n := by ring`\n7. 等式または同値を用いて書き換える。 絶対値では符号が消えます。 Lean：`rw [he, abs_neg]`\n8. 得られた証明を現在の結論に適用する。 逆数の評価を適用します。 Lean：`exact hN n hn`"
