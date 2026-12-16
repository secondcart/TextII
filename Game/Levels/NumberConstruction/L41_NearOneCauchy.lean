import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 41
Title "例26.1：1に近づく列はCauchy列"

Introduction "例26.1：1に近づく列はCauchy列。定義と既習の定理を一つずつ使いましょう。"

/-- 例26.1：1に近づく列はCauchy列。 -/
Statement : TextII.RatCauchy TextII.nearOne := by
  Hint "任意の正の誤差を取ります。"
  Hint (hidden := true) "入力例：`intro ε hε`。変数名は画面に合わせてください。"
  intro ε hε
  Hint "誤差を半分にして逆数の評価を得ます。"
  Hint (hidden := true) "入力例：`rcases TextII.recipSmall (ε / 2) (by linarith) with ⟨N, hN⟩`。変数名は画面に合わせてください。"
  rcases TextII.recipSmall (ε / 2) (by linarith) with ⟨N, hN⟩
  Hint "その添字を使います。"
  Hint (hidden := true) "入力例：`refine ⟨N, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨N, ?_⟩
  Hint "二つの十分先の添字を取ります。"
  Hint (hidden := true) "入力例：`intro m n hm hn`。変数名は画面に合わせてください。"
  intro m n hm hn
  Hint (strict := true) "第一の逆数の評価です。"
  Hint (hidden := true) "入力例：`have ha := hN m hm`。変数名は画面に合わせてください。"
  have ha := hN m hm
  Hint (strict := true) "第二の逆数の評価です。"
  Hint (hidden := true) "入力例：`have hb := hN n hn`。変数名は画面に合わせてください。"
  have hb := hN n hn
  Hint (strict := true) "定数1が打ち消し合います。"
  Hint (hidden := true) "入力例：`have he : TextII.nearOne m - TextII.nearOne n = TextII.recip m - TextII.recip n := by unfold TextII.nearOne; ring`。変数名は画面に合わせてください。"
  have he : TextII.nearOne m - TextII.nearOne n = TextII.recip m - TextII.recip n := by unfold TextII.nearOne; ring
  Hint "差を書き換えます。"
  Hint (hidden := true) "入力例：`rw [he]`。変数名は画面に合わせてください。"
  rw [he]
  Hint (strict := true) "0を経由する三角不等式です。"
  Hint (hidden := true) "入力例：`have ht := abs_sub_le (TextII.recip m) 0 (TextII.recip n)`。変数名は画面に合わせてください。"
  have ht := abs_sub_le (TextII.recip m) 0 (TextII.recip n)
  Hint "0との差と絶対値の符号を整理します。"
  Hint (hidden := true) "入力例：`rw [sub_zero, zero_sub, abs_neg] at ht`。変数名は画面に合わせてください。"
  rw [sub_zero, zero_sub, abs_neg] at ht
  Hint "二つの評価を組み合わせます。"
  Hint (hidden := true) "入力例：`linarith`。変数名は画面に合わせてください。"
  linarith

NewDefinition TextII.nearOne
NewTheorem TextII.recipSmall

Conclusion "この問題をクリアしました。次の問題へ進みましょう。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 任意の正の誤差を取ります。 Lean：`intro ε hε`\n2. 仮定を分解し、必要な証人や条件を取り出す。 誤差を半分にして逆数の評価を得ます。 Lean：`rcases TextII.recipSmall (ε / 2) (by linarith) with ⟨N, hN⟩`\n3. 現在のゴールに対応する証明操作を行う。 その添字を使います。 Lean：`refine ⟨N, ?_⟩`\n4. 仮定を置くか、任意の対象を固定する。 二つの十分先の添字を取ります。 Lean：`intro m n hm hn`\n5. 後で利用する中間結果を証明する。 第一の逆数の評価です。 Lean：`have ha := hN m hm`\n6. 後で利用する中間結果を証明する。 第二の逆数の評価です。 Lean：`have hb := hN n hn`\n7. 後で利用する中間結果を証明する。 定数1が打ち消し合います。 Lean：`have he : TextII.nearOne m - TextII.nearOne n = TextII.recip m - TextII.recip n := by unfold TextII.nearOne; ring`\n8. 等式または同値を用いて書き換える。 差を書き換えます。 Lean：`rw [he]`\n9. 後で利用する中間結果を証明する。 0を経由する三角不等式です。 Lean：`have ht := abs_sub_le (TextII.recip m) 0 (TextII.recip n)`\n10. 等式または同値を用いて書き換える。 0との差と絶対値の符号を整理します。 Lean：`rw [sub_zero, zero_sub, abs_neg] at ht`\n11. 線形の等式・不等式から結論を導く。 二つの評価を組み合わせます。 Lean：`linarith`"
