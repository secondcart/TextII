import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 44
Title "演習26.3(4)：異なる定数列は同値でない"

Introduction "演習26.3(4)：異なる定数列は同値でない。定義と既習の定理を一つずつ使いましょう。"

/-- 演習26.3(4)：異なる定数列は同値でない。 -/
Statement (q r : ℚ) (hne : q ≠ r) : ¬ TextII.seqRel (TextII.constSeq q) (TextII.constSeq r) := by
  Hint "同値と仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint (strict := true) "差が0でないことを示します。"
  Hint (hidden := true) "入力例：`have hd : q - r ≠ 0 := sub_ne_zero.mpr hne`。変数名は画面に合わせてください。"
  have hd : q - r ≠ 0 := sub_ne_zero.mpr hne
  Hint (strict := true) "絶対値は正です。"
  Hint (hidden := true) "入力例：`have hp : 0 < |q - r| := abs_pos.mpr hd`。変数名は画面に合わせてください。"
  have hp : 0 < |q - r| := abs_pos.mpr hd
  Hint "その絶対値を誤差として指定します。"
  Hint (hidden := true) "入力例：`rcases h |q - r| hp with ⟨N, hN⟩`。変数名は画面に合わせてください。"
  rcases h |q - r| hp with ⟨N, hN⟩
  Hint (strict := true) "添字 N で評価します。"
  Hint (hidden := true) "入力例：`have he := hN N (le_refl N)`。変数名は画面に合わせてください。"
  have he := hN N (le_refl N)
  Hint "定数列の差を展開します。"
  Hint (hidden := true) "入力例：`change |q - r| < |q - r| at he`。変数名は画面に合わせてください。"
  change |q - r| < |q - r| at he
  Hint "厳密な大小関係の反射性の否定に矛盾します。"
  Hint (hidden := true) "入力例：`exact (lt_irrefl _) he`。変数名は画面に合わせてください。"
  exact (lt_irrefl _) he

NewTheorem TextII.nearOneSame

Conclusion "この問題をクリアしました。次の問題へ進みましょう。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 同値と仮定します。 Lean：`intro h`\n2. 後で利用する中間結果を証明する。 差が0でないことを示します。 Lean：`have hd : q - r ≠ 0 := sub_ne_zero.mpr hne`\n3. 後で利用する中間結果を証明する。 絶対値は正です。 Lean：`have hp : 0 < |q - r| := abs_pos.mpr hd`\n4. 仮定を分解し、必要な証人や条件を取り出す。 その絶対値を誤差として指定します。 Lean：`rcases h |q - r| hp with ⟨N, hN⟩`\n5. 後で利用する中間結果を証明する。 添字 N で評価します。 Lean：`have he := hN N (le_refl N)`\n6. 定義上等しい具体的な式に読み替える。 定数列の差を展開します。 Lean：`change |q - r| < |q - r| at he`\n7. 得られた証明を現在の結論に適用する。 厳密な大小関係の反射性の否定に矛盾します。 Lean：`exact (lt_irrefl _) he`"
