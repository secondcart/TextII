import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 29
Title "乗法を保つ全射は存在しない"

Introduction "全射性だけで矛盾します。特定の写像の失敗ではなく、すべての候補を排除します。"

/-- 乗法を保つ全射は存在しない。 -/
Statement (f : ℤ → TextII.EvenInt) (hs : Function.Surjective f) (hm : ∀ m n : ℤ, (f (m * n)).val = (f m).val * (f n).val) : False := by
  Hint (strict := true) "左単位元の性質を偶数2に適用します。"
  Hint (hidden := true) "入力例：`have he := TextII.mulUnitImage f hs hm (TextII.evenDouble 1)`。変数名は画面に合わせてください。"
  have he := TextII.mulUnitImage f hs hm (TextII.evenDouble 1)
  Hint "偶数2の値を展開します。"
  Hint (hidden := true) "入力例：`change (f 1).val * 2 = 2 at he`。変数名は画面に合わせてください。"
  change (f 1).val * 2 = 2 at he
  Hint (strict := true) "整数の消去により1の像の値は1です。"
  Hint (hidden := true) "入力例：`have hone : (f 1).val = 1 := by omega`。変数名は画面に合わせてください。"
  have hone : (f 1).val = 1 := by omega
  Hint (strict := true) "1の像は偶数であるという証明を取ります。"
  Hint (hidden := true) "入力例：`have hev := (f 1).property`。変数名は画面に合わせてください。"
  have hev := (f 1).property
  Hint "値を1に書き換えます。"
  Hint (hidden := true) "入力例：`rw [hone] at hev`。変数名は画面に合わせてください。"
  rw [hone] at hev
  Hint "1が偶数でないことと矛盾します。"
  Hint (hidden := true) "入力例：`exact TextII.oneNotEven hev`。変数名は画面に合わせてください。"
  exact TextII.oneNotEven hev

NewTheorem TextII.mulUnitImage

Conclusion "この問題をクリアしました。次の問題へ進みましょう。\n\n### 証明の流れとLeanの対応\n1. 後で利用する中間結果を証明する。 左単位元の性質を偶数2に適用します。 Lean：`have he := TextII.mulUnitImage f hs hm (TextII.evenDouble 1)`\n2. 定義上等しい具体的な式に読み替える。 偶数2の値を展開します。 Lean：`change (f 1).val * 2 = 2 at he`\n3. 後で利用する中間結果を証明する。 整数の消去により1の像の値は1です。 Lean：`have hone : (f 1).val = 1 := by omega`\n4. 後で利用する中間結果を証明する。 1の像は偶数であるという証明を取ります。 Lean：`have hev := (f 1).property`\n5. 等式または同値を用いて書き換える。 値を1に書き換えます。 Lean：`rw [hone] at hev`\n6. 得られた証明を現在の結論に適用する。 1が偶数でないことと矛盾します。 Lean：`exact TextII.oneNotEven hev`"
